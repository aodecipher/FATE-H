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
  sorry

-- Typeclass instance: g32 is irreducible (so AdjoinRoot g32 is a field)
private instance g32_fact : Fact (Irreducible g32) := ⟨g32_irred⟩

-- AdjoinRoot g32 is a splitting field of f over ℚ
-- (its elements ±α, ±β where β² = 2 − α² are all four roots of f)
private lemma g32_isSplittingField :
    IsSplittingField ℚ (AdjoinRoot g32)
      nonempty_galois_mulEquiv_dihedralGroup_four_aux.f := by
  sorry

-- The finrank computation: [AdjoinRoot g32 : ℚ] = 4 × 2 = 8
private lemma g32_finrank : Module.finrank ℚ (AdjoinRoot g32) = 8 := by
  sorry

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
  -- Injectivity: distinct D₄ elements map to distinct automorphisms (proof by cases)
  -- Surjectivity: |D₄| = 8 = |Aut(L/ℚ)|, so injective implies bijective
  sorry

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
