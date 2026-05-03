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
  sorry
