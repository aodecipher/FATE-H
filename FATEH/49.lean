import Mathlib

open scoped Cardinal IntermediateField.algebraAdjoinAdjoin

/--
Prove that every finitely generated extension of $\mathbb{Q}$ can be embeded into $\mathbb{C}$.
-/
theorem exists_algHom_complex_injective {F : Type} [Field F] [Algebra ℚ F]
    (h : (⊤ : IntermediateField ℚ F).FG) : ∃ f : F →ₐ[ℚ] ℂ, Function.Injective f := by
  classical
  obtain ⟨gen, hgen⟩ := h
  -- Step 1. F is algebraic over the subring `Algebra.adjoin ℚ ↑gen`. We first show F is
  -- algebraic over the (full) intermediate field, then transfer to the subring.
  have hF_alg_top : Algebra.IsAlgebraic
      ↥(IntermediateField.adjoin ℚ (↑gen : Set F)) F := by
    refine ⟨fun x => ?_⟩
    refine ⟨Polynomial.X - Polynomial.C ⟨x, by rw [hgen]; trivial⟩,
      Polynomial.X_sub_C_ne_zero _, ?_⟩
    simp
  haveI hF_alg : Algebra.IsAlgebraic ↥(Algebra.adjoin ℚ (↑gen : Set F)) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hF_alg_top
  -- Step 2. Pick a transcendence basis `t ⊆ ↑gen`; it is finite.
  obtain ⟨t, ht_sub, ht⟩ :=
    exists_isTranscendenceBasis_subset (R := ℚ) (A := F) (↑gen : Set F)
  have ht_fin : t.Finite := gen.finite_toSet.subset ht_sub
  haveI : Fintype t := ht_fin.fintype
  -- Step 3. Pick a transcendence basis `tb ⊆ ℂ` of `ℂ` over `ℚ`; it is infinite by a
  -- cardinality argument (otherwise `ℂ` would be countable).
  obtain ⟨tb, htb⟩ := exists_isTranscendenceBasis ℚ ℂ
  haveI htb_inf : Infinite tb := by
    rw [Cardinal.infinite_iff]
    by_contra hle
    push_neg at hle
    have hbound := IsAlgClosed.cardinal_le_max_transcendence_basis'
      (R := ℚ) (K' := ℂ) (Subtype.val) htb
    rw [Cardinal.mk_complex, Cardinal.mkRat] at hbound
    have hcontr : Cardinal.continuum ≤ Cardinal.aleph0 := by
      calc Cardinal.continuum
          ≤ max (max Cardinal.aleph0 (Cardinal.mk ↑tb)) Cardinal.aleph0 := hbound
        _ = max Cardinal.aleph0 (Cardinal.mk ↑tb) := by simp
        _ ≤ Cardinal.aleph0 := max_le le_rfl hle.le
    exact lt_irrefl _ (Cardinal.aleph0_lt_continuum.trans_le hcontr)
  -- Step 4. Inject `t ↪ tb` (finite into infinite) and pull back to get
  -- `y : t → ℂ` algebraically independent over `ℚ`.
  let inj : t ↪ tb :=
    (Fintype.equivFin t).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding tb))
  let y : t → ℂ := (Subtype.val : tb → ℂ) ∘ inj
  have hy : AlgebraicIndependent ℚ y := htb.1.comp (inj : t → tb) inj.injective
  -- Step 5. Build `g : A →ₐ[ℚ] ℂ` for `A := Algebra.adjoin ℚ (Set.range (Subtype.val : t → F))`
  -- as `aeval y ∘ ht.aevalEquiv.symm` and observe it is injective.
  let A := Algebra.adjoin ℚ (Set.range ((↑) : t → F))
  let g : A →ₐ[ℚ] ℂ :=
    (MvPolynomial.aeval y).comp ht.1.aevalEquiv.symm.toAlgHom
  have hg_inj : Function.Injective g := by
    show Function.Injective
      ((MvPolynomial.aeval y : MvPolynomial t ℚ →ₐ[ℚ] ℂ) ∘ ht.1.aevalEquiv.symm)
    exact Function.Injective.comp hy ht.1.aevalEquiv.symm.injective
  -- Step 6. Equip ℂ with the A-algebra structure from `g`, supply the side conditions
  -- (no zero smul divisors, scalar tower over ℚ, F algebraic over A), and apply
  -- `IsAlgClosed.lift` to get `F →ₐ[A] ℂ`.
  letI : Algebra A ℂ := g.toAlgebra
  haveI : NoZeroSMulDivisors A ℂ := by
    refine ⟨fun {a c} hac => ?_⟩
    by_cases ha : a = 0
    · left; exact ha
    · right
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hac
      rcases mul_eq_zero.mp hac with h | h
      · exfalso; apply ha; exact hg_inj (by simpa using h)
      · exact h
  haveI : IsScalarTower ℚ A ℂ :=
    IsScalarTower.of_algebraMap_eq fun q => by
      show (algebraMap ℚ ℂ) q = (algebraMap A ℂ) ((algebraMap ℚ A) q)
      show (algebraMap ℚ ℂ) q = g ((algebraMap ℚ A) q)
      rw [AlgHom.commutes]
  haveI : Algebra.IsAlgebraic A F := ht.isAlgebraic
  let f' : F →ₐ[A] ℂ := IsAlgClosed.lift
  let f : F →ₐ[ℚ] ℂ := f'.restrictScalars ℚ
  refine ⟨f, ?_⟩
  exact f.toRingHom.injective
