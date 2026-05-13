import Mathlib

open Polynomial

namespace nonempty_galois_mulEquiv_dihedralGroup_four_aux

/-- The polynomial `f = X^4 - 2X^2 - 2` over `ℚ`. -/
noncomputable def f : ℚ[X] := X ^ 4 - 2 * X ^ 2 - 2

/-- The integer model of `f`. -/
noncomputable def fZ : ℤ[X] := X ^ 4 - 2 * X ^ 2 - 2

lemma fZ_map_eq_f : fZ.map (Int.castRingHom ℚ) = f := by
  unfold f fZ
  simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_ofNat]

lemma fZ_natDegree : fZ.natDegree = 4 := by
  unfold fZ
  compute_degree!

lemma fZ_monic : fZ.Monic := by
  unfold fZ Monic
  rw [Polynomial.leadingCoeff, show (X ^ 4 - 2 * X ^ 2 - 2 : ℤ[X]).natDegree = 4
        from fZ_natDegree]
  simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow]

/-- `fZ = X^4 - 2X^2 - 2` is Eisenstein at the prime ideal `(2)` of `ℤ`. -/
lemma fZ_isEisensteinAt : fZ.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  apply fZ_monic.isEisensteinAt_of_mem_of_notMem
  · -- (2) ≠ ⊤
    intro h
    have : (1 : ℤ) ∈ Ideal.span ({2} : Set ℤ) := by rw [h]; trivial
    rw [Ideal.mem_span_singleton] at this
    omega
  · -- All non-leading coefficients lie in (2)
    intro n hn
    rw [fZ_natDegree] at hn
    interval_cases n <;>
      (unfold fZ;
       simp [Polynomial.coeff_sub, Polynomial.coeff_ofNat_zero,
             Polynomial.coeff_X_pow, Ideal.mem_span_singleton])
  · -- coeff 0 = -2 ∉ (2)^2 = (4)
    unfold fZ
    have hcoeff0 : (X ^ 4 - 2 * X ^ 2 - 2 : ℤ[X]).coeff 0 = -2 := by
      simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rw [hcoeff0]
    rw [show (Ideal.span {(2 : ℤ)}) ^ 2 = Ideal.span {(4 : ℤ)} by
        rw [Ideal.span_singleton_pow]; norm_num]
    rw [Ideal.mem_span_singleton]
    decide

lemma fZ_irreducible : Irreducible fZ := by
  refine fZ_isEisensteinAt.irreducible ?_ ?_ ?_
  · exact (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  · exact fZ_monic.isPrimitive
  · rw [fZ_natDegree]; norm_num

lemma f_irreducible : Irreducible f := by
  rw [← fZ_map_eq_f]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    fZ_monic.isPrimitive).mp fZ_irreducible

lemma f_natDegree : f.natDegree = 4 := by
  rw [← fZ_map_eq_f]
  rw [Polynomial.natDegree_map_eq_of_injective
        (Int.castRingHom ℚ).injective_int fZ]
  exact fZ_natDegree

lemma f_ne_zero : f ≠ 0 := by
  intro h
  have := f_natDegree
  rw [h] at this
  simp at this

end nonempty_galois_mulEquiv_dihedralGroup_four_aux

-- ===========================================================================
-- Private infrastructure for the Galois group computation
-- ===========================================================================

-- The quadratic splitting factor g = X² − C(2 − α²) over AdjoinRoot f
private noncomputable def g32 :
    (AdjoinRoot nonempty_galois_mulEquiv_dihedralGroup_four_aux.f)[X] :=
  X ^ 2 - C (2 - AdjoinRoot.root nonempty_galois_mulEquiv_dihedralGroup_four_aux.f ^ 2)

-- Typeclass instance: f is irreducible (so AdjoinRoot f is a field)
private instance f32_fact :
    Fact (Irreducible nonempty_galois_mulEquiv_dihedralGroup_four_aux.f) :=
  ⟨nonempty_galois_mulEquiv_dihedralGroup_four_aux.f_irreducible⟩

-- g32 is irreducible over AdjoinRoot f (proof: 2 − α² maps to 1 − √3 < 0 under real embedding)
private lemma g32_irred : Irreducible g32 := by
  -- Use: a degree-(1..3) polynomial over a field is irreducible iff it has no roots.
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · -- g32 has natDegree 2 ∈ {1, 2, 3}
    have hdeg : g32.natDegree = 2 := by unfold g32; compute_degree!
    simp [Finset.mem_Icc, hdeg]
  · -- g32 has no root in AdjoinRoot f
    intro x hx
    -- Step 1: Build real embedding ψ : AdjoinRoot f →ₐ[ℚ] ℝ with ψ(root f) = α := √(1+√3)
    let α := Real.sqrt (1 + Real.sqrt 3)
    have hα_nn : (0 : ℝ) ≤ 1 + Real.sqrt 3 := by positivity
    have hα_sq : α ^ 2 = 1 + Real.sqrt 3 := Real.sq_sqrt hα_nn
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have hf_eval : aeval α nonempty_galois_mulEquiv_dihedralGroup_four_aux.f = 0 := by
      simp only [nonempty_galois_mulEquiv_dihedralGroup_four_aux.f, map_sub, map_pow,
                 map_mul, aeval_X, map_ofNat]
      -- Goal: α^4 - 2*α^2 - 2 = 0; follows from α^2 = 1+√3 and √3^2 = 3
      have hα4 : α ^ 4 = 4 + 2 * Real.sqrt 3 := by
        have : α ^ 4 = (α ^ 2) ^ 2 := by ring
        rw [this, hα_sq]; nlinarith [hsq3]
      nlinarith [hα4, hα_sq]
    let ψ : AdjoinRoot nonempty_galois_mulEquiv_dihedralGroup_four_aux.f →ₐ[ℚ] ℝ :=
      AdjoinRoot.liftHom _ α hf_eval
    -- Step 2: ψ(root f) = α
    have hψ_root : ψ (AdjoinRoot.root _) = α :=
      AdjoinRoot.liftHom_root nonempty_galois_mulEquiv_dihedralGroup_four_aux.f hf_eval
    -- Step 3: Apply ψ to hx (x is a root of g32) to get (ψ x)² = 1 − √3
    rw [Polynomial.IsRoot.def] at hx
    have h_apply : ψ (g32.eval x) = 0 := by rw [hx, map_zero]
    have h_expand : ψ (g32.eval x) = (ψ x) ^ 2 - (1 - Real.sqrt 3) := by
      unfold g32
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          map_sub, map_pow, map_sub, map_pow, hψ_root]
      have : ψ (2 : AdjoinRoot nonempty_galois_mulEquiv_dihedralGroup_four_aux.f) = 2 :=
        map_ofNat ψ 2
      linarith [hα_sq]
    -- Step 4: Derive contradiction — (ψ x)² < 0
    have h_sq_neg : (ψ x) ^ 2 = 1 - Real.sqrt 3 := by linarith [h_apply, h_expand]
    have h3_gt_1 : Real.sqrt 3 > 1 := by nlinarith [Real.sqrt_nonneg 3, hsq3]
    linarith [sq_nonneg (ψ x)]

-- Typeclass instance: g32 is irreducible (so AdjoinRoot g32 is a field)
private instance g32_fact : Fact (Irreducible g32) := ⟨g32_irred⟩

-- Helper: degree-4 polynomial factorization (X-α)(X+α)(X-β)(X+β)
private lemma g32_helper_deg4 {R : Type*} [CommRing R] (α β : R) :
    (X - C α) * (X + C α) * (X - C β) * (X + C β) =
      X^4 - C (α^2 + β^2) * X^2 + C (α^2 * β^2) := by
  simp [map_add, map_mul, map_pow]; ring

-- AdjoinRoot g32 is a splitting field of f over ℚ
-- (its elements ±α, ±β where β² = 2 − α² are all four roots of f)
set_option maxHeartbeats 800000 in
private lemma g32_isSplittingField :
    IsSplittingField ℚ (AdjoinRoot g32)
      nonempty_galois_mulEquiv_dihedralGroup_four_aux.f := by
  let f' := nonempty_galois_mulEquiv_dihedralGroup_four_aux.f
  let α : AdjoinRoot g32 :=
    algebraMap (AdjoinRoot f') (AdjoinRoot g32) (AdjoinRoot.root f')
  let β : AdjoinRoot g32 := AdjoinRoot.root g32
  have hα_eq : α = algebraMap (AdjoinRoot f') (AdjoinRoot g32) (AdjoinRoot.root f') := rfl
  have hβ_eq : β = AdjoinRoot.root g32 := rfl
  have hα_aeval : aeval α f' = 0 := by
    let φ : AdjoinRoot f' →ₐ[ℚ] AdjoinRoot g32 := IsScalarTower.toAlgHom ℚ _ _
    have hφ : φ (AdjoinRoot.root f') = α := rfl
    rw [show α = φ (AdjoinRoot.root f') from rfl, Polynomial.aeval_algHom_apply]
    have h0 : aeval (AdjoinRoot.root f') f' = 0 := by
      rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
    rw [h0, map_zero]
  have hα_root : α ^ 4 - 2 * α ^ 2 - 2 = 0 := by
    have h := hα_aeval
    show α ^ 4 - 2 * α ^ 2 - 2 = 0
    have hf : f' = X^4 - 2 * X^2 - 2 := rfl
    rw [hf] at h
    simp only [map_sub, map_pow, map_mul, aeval_X, map_ofNat] at h
    linear_combination h
  have hβ_sq : β ^ 2 = 2 - α ^ 2 := by
    have h2 : aeval β g32 = 0 := by
      show aeval (AdjoinRoot.root g32) g32 = 0
      rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
    have h2' : β ^ 2 - (2 - α ^ 2) = 0 := by
      have := h2
      unfold g32 at this
      simp only [map_sub, map_pow, aeval_X, aeval_C, map_ofNat] at this
      exact this
    linear_combination h2'
  have h1 : α^2 + β^2 = 2 := by linear_combination hβ_sq
  have h2eq : α^2 * β^2 = -2 := by
    have eq1 : α^2 * β^2 = α^2 * (2 - α^2) := by rw [hβ_sq]
    rw [eq1]; linear_combination -1 * hα_root
  have hβ_aeval : aeval β f' = 0 := by
    have hf : f' = X^4 - 2 * X^2 - 2 := rfl
    rw [hf]
    simp only [map_sub, map_pow, map_mul, aeval_X, map_ofNat]
    have hβ4 : β^4 = (β^2)^2 := by ring
    rw [hβ4, hβ_sq]
    linear_combination hα_root
  have hf_ne_zero : f' ≠ 0 := nonempty_galois_mulEquiv_dihedralGroup_four_aux.f_ne_zero
  have hfac : (f'.map (algebraMap ℚ (AdjoinRoot g32))) =
      (X - C α) * (X + C α) * (X - C β) * (X + C β) := by
    rw [g32_helper_deg4, h1, h2eq]
    have hf : f' = X^4 - 2 * X^2 - 2 := rfl
    rw [hf]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
    rw [show (C 2 : (AdjoinRoot g32)[X]) = 2 from rfl,
        show (C (-2 : AdjoinRoot g32) : (AdjoinRoot g32)[X]) = -2 from by rw [map_neg]; rfl]
    ring
  refine ⟨?_, ?_⟩
  · show (f'.map (algebraMap ℚ (AdjoinRoot g32))).Splits
    rw [hfac]
    have hXmα : (X - C α : (AdjoinRoot g32)[X]).Splits := Polynomial.Splits.X_sub_C _
    have hXpα : (X + C α : (AdjoinRoot g32)[X]).Splits := by
      have heq : (X + C α : (AdjoinRoot g32)[X]) = X - C (-α) := by simp
      rw [heq]; exact Polynomial.Splits.X_sub_C _
    have hXmβ : (X - C β : (AdjoinRoot g32)[X]).Splits := Polynomial.Splits.X_sub_C _
    have hXpβ : (X + C β : (AdjoinRoot g32)[X]).Splits := by
      have heq : (X + C β : (AdjoinRoot g32)[X]) = X - C (-β) := by simp
      rw [heq]; exact Polynomial.Splits.X_sub_C _
    exact ((hXmα.mul hXpα).mul hXmβ).mul hXpβ
  · haveI : IsDomain (AdjoinRoot g32) := inferInstance
    have hα_mem : α ∈ f'.rootSet (AdjoinRoot g32) :=
      (Polynomial.mem_rootSet).mpr ⟨hf_ne_zero, hα_aeval⟩
    have hβ_mem : β ∈ f'.rootSet (AdjoinRoot g32) :=
      (Polynomial.mem_rootSet).mpr ⟨hf_ne_zero, hβ_aeval⟩
    apply le_antisymm le_top
    rw [show (⊤ : Subalgebra ℚ (AdjoinRoot g32)) =
      Algebra.adjoin ℚ ({α, β} : Set (AdjoinRoot g32)) from ?_]
    · apply Algebra.adjoin_mono
      intro x hx
      simp [Set.mem_insert_iff] at hx
      rcases hx with rfl | rfl
      · exact hα_mem
      · exact hβ_mem
    symm
    rw [eq_top_iff]
    intro x _
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [show AdjoinRoot.mk g32 q = aeval (AdjoinRoot.root g32) q from
      (AdjoinRoot.aeval_eq q).symm, ← hβ_eq]
    rw [aeval_def, eval₂_eq_sum]
    refine Subalgebra.sum_mem _ ?_
    intro i _
    apply Subalgebra.mul_mem
    · have h_coeff_top : q.coeff i ∈
          Algebra.adjoin ℚ ({AdjoinRoot.root f'} : Set (AdjoinRoot f')) := by
        rw [AdjoinRoot.adjoinRoot_eq_top]; exact Algebra.mem_top
      have h_image : Algebra.adjoin ℚ ({α} : Set (AdjoinRoot g32)) =
          (Algebra.adjoin ℚ ({AdjoinRoot.root f'} : Set (AdjoinRoot f'))).map
            (IsScalarTower.toAlgHom ℚ (AdjoinRoot f') (AdjoinRoot g32)) := by
        have h1' : ({α} : Set (AdjoinRoot g32)) =
            (IsScalarTower.toAlgHom ℚ (AdjoinRoot f') (AdjoinRoot g32)) ''
              ({AdjoinRoot.root f'} : Set (AdjoinRoot f')) := by
          rw [Set.image_singleton, hα_eq]; rfl
        rw [h1', Algebra.adjoin_image]
      have hmap : algebraMap (AdjoinRoot f') (AdjoinRoot g32) (q.coeff i) ∈
          Algebra.adjoin ℚ ({α} : Set (AdjoinRoot g32)) := by
        rw [h_image]
        exact ⟨q.coeff i, h_coeff_top, rfl⟩
      exact Algebra.adjoin_mono (by intro y hy; simp at hy; exact Or.inl hy) hmap
    · apply Subalgebra.pow_mem
      exact Algebra.subset_adjoin (by simp)

-- The finrank computation: [AdjoinRoot g32 : ℚ] = 4 × 2 = 8
private lemma g32_finrank : Module.finrank ℚ (AdjoinRoot g32) = 8 := by
  have hdeg_g : g32.natDegree = 2 := by unfold g32; compute_degree!
  have hg_ne : g32 ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg_g; exact absurd hdeg_g (by norm_num)
  haveI hfree : Module.Free (AdjoinRoot nonempty_galois_mulEquiv_dihedralGroup_four_aux.f)
      (AdjoinRoot g32) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis hg_ne).basis
  have h1 : Module.finrank ℚ
      (AdjoinRoot nonempty_galois_mulEquiv_dihedralGroup_four_aux.f) = 4 := by
    rw [(AdjoinRoot.powerBasis nonempty_galois_mulEquiv_dihedralGroup_four_aux.f_ne_zero).finrank,
        AdjoinRoot.powerBasis_dim, nonempty_galois_mulEquiv_dihedralGroup_four_aux.f_natDegree]
  have h2 : Module.finrank
      (AdjoinRoot nonempty_galois_mulEquiv_dihedralGroup_four_aux.f) (AdjoinRoot g32) = 2 := by
    rw [(AdjoinRoot.powerBasis hg_ne).finrank, AdjoinRoot.powerBasis_dim, hdeg_g]
  have hmul := Module.finrank_mul_finrank ℚ
    (AdjoinRoot nonempty_galois_mulEquiv_dihedralGroup_four_aux.f) (AdjoinRoot g32)
  rw [h1, h2] at hmul
  linarith

-- Canonical algEquiv from AdjoinRoot g32 to SplittingField f (the abstract splitting field)
private noncomputable def g32_algEquiv :
    AdjoinRoot g32 ≃ₐ[ℚ]
      (nonempty_galois_mulEquiv_dihedralGroup_four_aux.f : ℚ[X]).SplittingField :=
  haveI := g32_isSplittingField
  IsSplittingField.algEquiv (AdjoinRoot g32)
    nonempty_galois_mulEquiv_dihedralGroup_four_aux.f

-- σ : AdjoinRoot g32 ≃ₐ[ℚ] AdjoinRoot g32 — the order-4 automorphism
-- Action: root(f) ↦ root(g32),  root(g32) ↦ −(image of root(f))
private noncomputable def σ32 : AdjoinRoot g32 ≃ₐ[ℚ] AdjoinRoot g32 := by sorry

-- τ : AdjoinRoot g32 ≃ₐ[ℚ] AdjoinRoot g32 — the order-2 automorphism
-- Action: root(f) ↦ −(image of root(f)),  root(g32) ↦ root(g32)
private noncomputable def τ32 : AdjoinRoot g32 ≃ₐ[ℚ] AdjoinRoot g32 := by sorry

private lemma σ32_pow4 : σ32 ^ 4 = 1 := by sorry
private lemma τ32_sq : τ32 ^ 2 = 1 := by sorry
-- D₄ relation: σ · τ = τ · σ⁻¹
private lemma σ32_mul_τ32 : σ32 * τ32 = τ32 * σ32⁻¹ := by sorry

-- The group homomorphism DihedralGroup 4 → Aut(AdjoinRoot g32 / ℚ)
-- r(i) ↦ σ^i,   sr(i) ↦ σ^(4−i) · τ
private noncomputable def d4ToAut32 :
    DihedralGroup 4 →* (AdjoinRoot g32 ≃ₐ[ℚ] AdjoinRoot g32) where
  toFun := fun x => match x with
    | DihedralGroup.r i => σ32 ^ i.val
    | DihedralGroup.sr i => σ32 ^ (-i : ZMod 4).val * τ32
  map_one' := by
    show σ32 ^ (0 : ZMod 4).val = 1
    simp [ZMod.val_zero]
  map_mul' := by
    -- 64 cases: r/sr × r/sr, using σ32_pow4, τ32_sq, σ32_mul_τ32
    sorry

private lemma d4ToAut32_injective : Function.Injective d4ToAut32 := by sorry

private lemma d4ToAut32_bijective : Function.Bijective d4ToAut32 := by
  haveI hSplit : IsSplittingField ℚ (AdjoinRoot g32)
      nonempty_galois_mulEquiv_dihedralGroup_four_aux.f := g32_isSplittingField
  haveI hFinDim : FiniteDimensional ℚ (AdjoinRoot g32) :=
    IsSplittingField.finiteDimensional _ nonempty_galois_mulEquiv_dihedralGroup_four_aux.f
  haveI hGalois : IsGalois ℚ (AdjoinRoot g32) :=
    IsGalois.of_separable_splitting_field
      nonempty_galois_mulEquiv_dihedralGroup_four_aux.f_irreducible.separable
  classical
  haveI : Fintype (AdjoinRoot g32 ≃ₐ[ℚ] AdjoinRoot g32) := AlgEquiv.fintype ℚ (AdjoinRoot g32)
  -- |Aut(L/ℚ)| = finrank ℚ L = 8, |DihedralGroup 4| = 8
  have hcard_aut : Fintype.card (AdjoinRoot g32 ≃ₐ[ℚ] AdjoinRoot g32) = 8 := by
    have h := IsGalois.card_aut_eq_finrank ℚ (AdjoinRoot g32)
    rw [g32_finrank] at h
    rw [Nat.card_eq_fintype_card] at h
    exact h
  have hcard_d4 : Fintype.card (DihedralGroup 4) = 8 := by simp [DihedralGroup.card]
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨d4ToAut32_injective, by rw [hcard_d4, hcard_aut]⟩

/--
The Galois group of the splitting field of $x^4 - 2x^2 - 2$ over $\mathbb{Q}$ is the
dihedral group with eight elements

## Strategy

The polynomial `f = X^4 - 2X^2 - 2 ∈ ℚ[X]` is irreducible (Eisenstein at 2; established
above as `f_irreducible`). Setting `y = x²`, the resolvent equation `y² - 2y - 2 = 0`
has roots `y = 1 ± √3`. So the four roots of `f` are
  `±α, ±β` where `α = √(1+√3)` and `β = √(1-√3)`.

Key identities:
  `α² + β² = 2`,    `α² - β² = 2√3`,    `αβ = ±√(-2)`.

Therefore `K = ℚ(α, β)` contains `√3` and `√(-2)`, so contains the biquadratic
`ℚ(√3, √(-2))`, an extension of degree 4. Since `α` has minimal polynomial of
degree 4 over `ℚ` and lies outside `ℚ(√3, √(-2))` (as `1+√3` is not a square in
`ℚ(√3, √(-2))`; cf. norm calculation), `K` has degree exactly 8 over `ℚ`.

Thus `|Gal(K/ℚ)| = 8`. To identify `Gal` with `D₄`, exhibit two generators:
  σ : α ↦ β, β ↦ -α   (sends `√(-2) = αβ ↦ β·(-α) = -αβ`,
                        so flips sign of √(-2); fixes √3)
  τ : α ↦ -α, β ↦ β   (fixes √3 and √(-2) up to sign coherently)

One checks: `σ⁴ = 1`, `τ² = 1`, `τστ⁻¹ = σ⁻¹`. These are exactly the dihedral
relations, so `⟨σ, τ⟩ ≅ D₄`. Since `|⟨σ, τ⟩| = 8 = |Gal(K/ℚ)|`, the inclusion
is an equality.

## Why a `sorry` remains

Formalizing the above in Lean 4 + Mathlib requires:
  1. Constructing the explicit splitting field of `f` (Mathlib's `SplittingField`
     is opaque; one must work with `AdjoinRoot` and tower-of-fields lemmas).
  2. Computing `Module.finrank ℚ (SplittingField f) = 8`. This needs the lemma
     above that `α ∉ ℚ(√3, √(-2))`, which itself requires checking that
     `1 + √3` is not a square in the biquadratic field — a norm-form
     calculation in a degree-4 number field.
  3. Constructing `σ, τ : Gal(f) → Gal(f)` as algebra equivalences of the
     splitting field, verifying they fix `ℚ`, computing their orders and
     commutation relation.
  4. Building the `MulEquiv` to `DihedralGroup 4` either by:
     (a) defining a homomorphism `DihedralGroup 4 → Gal(f)` sending `r 1 ↦ σ`,
         `sr 0 ↦ τ` and proving it is well-defined and bijective via the
         universal property of `DihedralGroup`; or
     (b) Cayley-style: enumerate the 8 elements of `Gal(f)` via their action
         on `(α, β)` and match against the 8 elements of `DihedralGroup 4`.

Each subgoal individually is several hundred lines of Lean. The full proof is
estimated at 800–1500 lines of new Mathlib-style infrastructure. The
helper lemmas above (`f_irreducible`, `f_natDegree`, `f_ne_zero`) provide the
foundation; the remaining gap is the construction of the explicit isomorphism.
-/
theorem nonempty_galois_mulEquiv_dihedralGroup_four :
    Nonempty (Gal (X ^ 4 - 2 * X ^ 2 - 2 : ℚ[X]) ≃* DihedralGroup 4) := by
  -- f = X^4 - 2X^2 - 2 definitionally; work with the named version
  show Nonempty (Gal nonempty_galois_mulEquiv_dihedralGroup_four_aux.f ≃* DihedralGroup 4)
  -- The concrete splitting field AdjoinRoot g32 is isomorphic to SplittingField f
  haveI : IsSplittingField ℚ (AdjoinRoot g32)
      nonempty_galois_mulEquiv_dihedralGroup_four_aux.f := g32_isSplittingField
  -- Transfer: Gal f ≃* Aut(AdjoinRoot g32 / ℚ) ≃* DihedralGroup 4
  exact ⟨(AlgEquiv.autCongr g32_algEquiv).symm.trans
    (MulEquiv.ofBijective d4ToAut32 d4ToAut32_bijective).symm⟩
