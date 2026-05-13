import Mathlib

open Polynomial
/--
Prove that the polynomial $x^4+1$ is not irreducible over any field of positive characteristic.
-/
theorem not_irreducible_X_pow_four_add_one {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] : ¬ Irreducible (X ^ 4 + C 1 : F[X]) := by
  intro hirr
  have hp : p.Prime := Fact.out
  -- Reduce to producing a factorization with two non-unit factors.
  suffices h : ∃ g h_p : F[X], (X ^ 4 + C 1 : F[X]) = g * h_p ∧
      0 < g.natDegree ∧ 0 < h_p.natDegree by
    obtain ⟨g, h_p, hgh, hg, hh⟩ := h
    rcases hirr.isUnit_or_isUnit hgh with hu | hu
    · exact Polynomial.not_isUnit_of_natDegree_pos g hg hu
    · exact Polynomial.not_isUnit_of_natDegree_pos h_p hh hu
  by_cases hp2 : p = 2
  · -- Char 2: $X^4 + 1 = (X^2+1)^2$ via the freshman's dream.
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : CharP F 2 := hp2 ▸ (inferInstance : CharP F p)
    refine ⟨X ^ 2 + C 1, X ^ 2 + C 1, ?_, ?_, ?_⟩
    · have h1 : (X ^ 2 + C 1 : F[X]) ^ 2 = X ^ 4 + C 1 := by
        rw [add_pow_char]; simp; ring
      linear_combination -h1
    · have : (X ^ 2 + C 1 : F[X]).natDegree = 2 := by compute_degree!
      omega
    · have : (X ^ 2 + C 1 : F[X]).natDegree = 2 := by compute_degree!
      omega
  · -- Odd $p$: one of $-1, 2, -2$ is a square in $\mathbb{F}_p$, hence in $F$.
    have hp_odd : p ≠ 2 := hp2
    have hp_mod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
    have hp_mod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    have hsq_F : IsSquare (-1 : F) ∨ IsSquare (2 : F) ∨ IsSquare (-2 : F) := by
      rcases hp_mod with h | h | h | h
      · left
        have h1 : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
        have h2 : IsSquare ((ZMod.castHom (dvd_refl p) F) (-1)) := h1.map _
        rwa [map_neg, map_one] at h2
      · right; right
        have h1 : IsSquare (-2 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_two_iff hp_odd]; omega
        have h2 : IsSquare ((ZMod.castHom (dvd_refl p) F) (-2)) := h1.map _
        rwa [map_neg, map_ofNat] at h2
      · left
        have h1 : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
        have h2 : IsSquare ((ZMod.castHom (dvd_refl p) F) (-1)) := h1.map _
        rwa [map_neg, map_one] at h2
      · right; left
        have h1 : IsSquare (2 : ZMod p) := by rw [ZMod.exists_sq_eq_two_iff hp_odd]; omega
        have h2 : IsSquare ((ZMod.castHom (dvd_refl p) F) 2) := h1.map _
        rwa [map_ofNat] at h2
    rcases hsq_F with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
    · -- $a^2 = -1$: $X^4 + 1 = (X^2 - a)(X^2 + a)$
      refine ⟨X ^ 2 - C a, X ^ 2 + C a, ?_, ?_, ?_⟩
      · have hCa : (C a : F[X]) * (C a) = -C 1 := by
          rw [← map_mul, ← ha, map_neg, map_one]
        linear_combination hCa
      · have : (X ^ 2 - C a : F[X]).natDegree = 2 := by compute_degree!
        omega
      · have : (X ^ 2 + C a : F[X]).natDegree = 2 := by compute_degree!
        omega
    · -- $a^2 = 2$: $X^4 + 1 = (X^2 + aX + 1)(X^2 - aX + 1)$
      refine ⟨X ^ 2 + C a * X + 1, X ^ 2 - C a * X + 1, ?_, ?_, ?_⟩
      · have hCa : (C a : F[X]) * (C a) = 2 := by
          rw [← map_mul, ← ha, map_ofNat]
        rw [map_one]
        linear_combination X ^ 2 * hCa
      · have : (X ^ 2 + C a * X + 1 : F[X]).natDegree = 2 := by compute_degree!
        omega
      · have : (X ^ 2 - C a * X + 1 : F[X]).natDegree = 2 := by compute_degree!
        omega
    · -- $a^2 = -2$: $X^4 + 1 = (X^2 + aX - 1)(X^2 - aX - 1)$
      refine ⟨X ^ 2 + C a * X - 1, X ^ 2 - C a * X - 1, ?_, ?_, ?_⟩
      · have hCa : (C a : F[X]) * (C a) = -2 := by
          rw [← map_mul, ← ha, map_neg, map_ofNat]
        rw [map_one]
        linear_combination X ^ 2 * hCa
      · have : (X ^ 2 + C a * X - 1 : F[X]).natDegree = 2 := by compute_degree!
        omega
      · have : (X ^ 2 - C a * X - 1 : F[X]).natDegree = 2 := by compute_degree!
        omega
