import Mathlib

open Algebra

open scoped IntermediateField

namespace FATEH47

/-- 3 has no cube root in ℚ. -/
private lemma no_rat_cube_three : ∀ b : ℚ, b ^ 3 ≠ 3 := by
  intro b hb
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h_real : (b : ℝ) ^ 3 = ((3 : ℤ) : ℝ) := by
    have : ((b : ℝ)) ^ 3 = ((b ^ 3 : ℚ) : ℝ) := by push_cast; ring
    rw [this, hb]; push_cast; rfl
  have hmult : multiplicity ((3 : ℕ) : ℤ) (3 : ℤ) = 1 := by
    show multiplicity (3 : ℤ) (3 : ℤ) = 1
    exact multiplicity_self
  have h_irrat : Irrational (b : ℝ) := by
    refine irrational_nrt_of_n_not_dvd_multiplicity 3 (by norm_num : (3 : ℤ) ≠ 0) 3 h_real ?_
    rw [hmult]; decide
  exact h_irrat ⟨b, rfl⟩

/-- X^9 - 3 is irreducible over ℚ. -/
private lemma X9_sub_3_irreducible :
    Irreducible (Polynomial.X ^ 9 - Polynomial.C (3 : ℚ)) := by
  apply X_pow_sub_C_irreducible_of_odd (by decide : Odd 9)
  intro p hp hp9
  -- p prime and p ∣ 9 = 3^2 implies p = 3
  have hp3 : p = 3 := by
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9] at hp9
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hp9)
  subst hp3
  exact no_rat_cube_three

/-- The minimal polynomial of β over ℚ when β^9 = 3. -/
private lemma minpoly_eq_of_pow9_eq_three {L : Type*} [Field L] [Algebra ℚ L] [Nontrivial L]
    (β : L) (hβ : β ^ 9 = 3) :
    minpoly ℚ β = Polynomial.X ^ 9 - Polynomial.C (3 : ℚ) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic X9_sub_3_irreducible
  · simp [Polynomial.aeval_C, hβ]
  · exact (Polynomial.monic_X_pow_sub_C _ (by decide : (9 : ℕ) ≠ 0))

end FATEH47

/--
Let $\zeta$ be a primitive $9$-th root of unity in $\mathbb{C}$, so $\zeta^9 = 1$, and let
$\omega = \zeta^3$ be a primitive $3$-rd root of unity, so $\omega^3 = 1$. If $\alpha^3 = 3$,
show that $\alpha$ is not a cube in $\mathbb{Q}(\zeta)$.
-/
theorem not_exists_eq_pow_three_of_pow_three_eq_three (α : ℂ) (hα : α ^ 3 = 3) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ 9) : ¬ ∃ β : ℚ⟮ζ⟯, α = β ^ 3 := by
  rintro ⟨β, hβ⟩
  -- ζ is integral over ℚ
  have hζ_int_Z : IsIntegral ℤ ζ := hζ.isIntegral (by norm_num : 0 < 9)
  have hζ_int : IsIntegral ℚ ζ := hζ_int_Z.tower_top
  -- ℚ⟮ζ⟯ is finite-dimensional over ℚ
  haveI : FiniteDimensional ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
    IntermediateField.adjoin.finiteDimensional hζ_int
  -- (β : ℂ) ^ 9 = 3
  have hβ9_C : ((β : ℂ)) ^ 9 = 3 := by
    have : ((β : ℂ)) ^ 9 = (((β : ℂ)) ^ 3) ^ 3 := by ring
    rw [this, ← hβ, hα]
  -- β^9 = 3 in ℚ⟮ζ⟯ via injectivity of the inclusion to ℂ
  have hβ9 : β ^ 9 = (3 : ℚ⟮ζ⟯) := by
    apply (algebraMap (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) ℂ).injective
    push_cast
    exact hβ9_C
  -- (minpoly ℚ β).natDegree = 9
  have h_deg9 : (minpoly ℚ β).natDegree = 9 := by
    rw [FATEH47.minpoly_eq_of_pow9_eq_three β hβ9, Polynomial.natDegree_X_pow_sub_C]
  -- finrank ℚ ℚ⟮ζ⟯ = totient 9 = 6
  have h_finrank : Module.finrank ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) = 6 := by
    rw [IntermediateField.adjoin.finrank hζ_int]
    have h_minpoly_ζ : minpoly ℚ ζ = Polynomial.cyclotomic 9 ℚ :=
      (Polynomial.cyclotomic_eq_minpoly_rat hζ (by norm_num : 0 < 9)).symm
    rw [h_minpoly_ζ, Polynomial.natDegree_cyclotomic]
    decide
  -- minpoly degree divides finrank
  have hβ_int : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  have h_dvd : (minpoly ℚ β).natDegree ∣
      Module.finrank ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
    minpoly.degree_dvd hβ_int
  rw [h_deg9, h_finrank] at h_dvd
  exact absurd h_dvd (by decide)
