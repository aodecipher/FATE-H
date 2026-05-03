import Mathlib

open scoped Cardinal

/-- For a transcendence basis `x` of an algebraically closed field over a base ring, the
ring equivalence built from a permutation of the basis sends each basis element to
its image under the permutation. -/
private lemma IsAlgClosed.equivOfTranscendenceBasis_apply_basis
    {R : Type*} [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsAlgClosed K]
    {ι : Type*} (x : ι → K) (hx : IsTranscendenceBasis R x) (e : Equiv.Perm ι) (i : ι) :
    IsAlgClosed.equivOfTranscendenceBasis x x e hx hx (x i) = x (e i) := by
  -- Set up the algebraic closure structure on the adjoin.
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis x hx
  -- Element of the adjoin corresponding to `x i`.
  set y : Algebra.adjoin R (Set.range x) := hx.1.aevalEquiv (MvPolynomial.X i)
  have hy : (y : K) = x i := by
    simp [y]
  -- Element of the adjoin corresponding to `x (e i)`.
  set y' : Algebra.adjoin R (Set.range x) := hx.1.aevalEquiv (MvPolynomial.X (e i))
  have hy' : (y' : K) = x (e i) := by
    simp [y']
  -- The intermediate ring equiv on the adjoin sends `y` to `y'`.
  have hyy' :
      (hx.1.aevalEquiv.symm.toRingEquiv.trans
          ((AlgEquiv.ofAlgHom (MvPolynomial.rename e) (MvPolynomial.rename e.symm)
              (by ext; simp) (by ext; simp)).toRingEquiv.trans
            hx.1.aevalEquiv.toRingEquiv)) y = y' := by
    show hx.1.aevalEquiv ((MvPolynomial.rename e) (hx.1.aevalEquiv.symm y)) = y'
    have hsymm : hx.1.aevalEquiv.symm y = MvPolynomial.X i := by
      simp [y]
    rw [hsymm, MvPolynomial.rename_X]
  -- Unfold `equivOfTranscendenceBasis`.
  show
    (IsAlgClosure.equivOfEquiv (R := Algebra.adjoin R (Set.range x))
      (S := Algebra.adjoin R (Set.range x)) K K _) (x i) = x (e i)
  rw [← hy, ← hy']
  -- Use `equivOfEquiv_algebraMap`.
  show
    (IsAlgClosure.equivOfEquiv (R := Algebra.adjoin R (Set.range x))
      (S := Algebra.adjoin R (Set.range x)) K K _)
      (algebraMap (Algebra.adjoin R (Set.range x)) K y) =
        algebraMap (Algebra.adjoin R (Set.range x)) K y'
  rw [IsAlgClosure.equivOfEquiv_algebraMap, hyy']

/--
Prove that the cardinality $\mathrm{Aut}(\CC)$ (i.e. the group of field automorphism of $\CC$)
is infinite.
-/
theorem infinite_complex_algEquiv : Infinite (ℂ ≃ₐ[ℚ] ℂ) := by
  -- Get a transcendence basis of ℂ over ℤ.
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ ℂ
  -- The basis `s` must be infinite, since ℂ is uncountable while ℤ is countable.
  have hs_inf : Infinite s := by
    have hbound : Cardinal.mk ℂ ≤ max (max (Cardinal.mk ℤ) (Cardinal.mk s)) Cardinal.aleph0 :=
      IsAlgClosed.cardinal_le_max_transcendence_basis' (R := ℤ) (K' := ℂ) (ι' := s)
        (Subtype.val) hs
    rw [Cardinal.mk_complex, Cardinal.mk_int] at hbound
    have hcontℵ : Cardinal.aleph0 < Cardinal.continuum := Cardinal.aleph0_lt_continuum
    rw [Cardinal.infinite_iff]
    by_contra hle
    push_neg at hle
    have hslt : Cardinal.mk s < Cardinal.aleph0 := hle
    have : Cardinal.continuum ≤ Cardinal.aleph0 := by
      calc Cardinal.continuum
          ≤ max (max Cardinal.aleph0 (Cardinal.mk s)) Cardinal.aleph0 := hbound
        _ = max Cardinal.aleph0 (Cardinal.mk s) := by simp
        _ ≤ Cardinal.aleph0 := max_le le_rfl hslt.le
    exact (lt_irrefl _) (hcontℵ.trans_le this)
  haveI : Infinite (Equiv.Perm s) := instInfinitePerm
  refine Infinite.of_injective
    (fun (e : Equiv.Perm s) =>
      AlgEquiv.ofRingEquiv (R := ℚ) (A₁ := ℂ) (A₂ := ℂ)
        (f := IsAlgClosed.equivOfTranscendenceBasis (R := ℤ)
          (Subtype.val : s → ℂ) (Subtype.val : s → ℂ) e hs hs)
        (fun q => by exact map_ratCast _ q))
    ?_
  intro e₁ e₂ heq
  ext i
  have h1 :=
    IsAlgClosed.equivOfTranscendenceBasis_apply_basis (Subtype.val : s → ℂ) hs e₁ i
  have h2 :=
    IsAlgClosed.equivOfTranscendenceBasis_apply_basis (Subtype.val : s → ℂ) hs e₂ i
  have happ : (IsAlgClosed.equivOfTranscendenceBasis (R := ℤ)
        (Subtype.val : s → ℂ) (Subtype.val : s → ℂ) e₁ hs hs : ℂ → ℂ) (i : ℂ) =
      (IsAlgClosed.equivOfTranscendenceBasis (R := ℤ)
        (Subtype.val : s → ℂ) (Subtype.val : s → ℂ) e₂ hs hs : ℂ → ℂ) (i : ℂ) := by
    have := congrArg (fun (f : ℂ ≃ₐ[ℚ] ℂ) => f (i : ℂ)) heq
    simpa [AlgEquiv.ofRingEquiv_apply] using this
  rw [h1, h2] at happ
  exact happ
