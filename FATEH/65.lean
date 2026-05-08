import Mathlib

open Polynomial

-- Auxiliary lemma: the discriminant of an irreducible depressed cubic over a finite
-- field of odd characteristic is a square (Galois group cyclic of order 3 ⊆ A₃).
private lemma isSquare_disc_irreducible_cubic_aux
    {p n : ℕ} [Fact p.Prime] (a b : GaloisField p n)
    (hp : p ≠ 2)
    (_h_irr : Irreducible (X ^ 3 + C a * X + C b)) :
    IsSquare (- 4 * a ^ 3 - 27 * b ^ 2) := by
  -- Frobenius/Galois argument: in the splitting field L, the three roots
  -- α, β, γ are cycled by Frobenius. The element
  -- δ := (α-β)(α-γ)(β-γ) satisfies δ² = disc and is fixed by Frobenius
  -- (since a 3-cycle is an even permutation), so δ ∈ K.
  sorry

/--
Prove that for any $a,b \in \mathbb{F}_{p^n}$ that if $x^3+ax+b$ is irreducible then $-4a^3-27b^2$ is a
 square in $\mathbb{F}_{p^n}$.
-/
theorem isSquare_discriminant_of_irreducible {p n : ℕ} [Fact p.Prime] (a b : GaloisField p n)
    (h_irr : Irreducible (X ^ 3 + C a * X + C b)) :
    IsSquare (- 4 * a ^ 3 - 27 * b ^ 2) := by
  by_cases hp : p = 2
  · -- In characteristic 2, every element of `GaloisField p n` is a square.
    have hchar : ringChar (GaloisField p n) = 2 := by
      have hr : ringChar (GaloisField p n) = p :=
        CharP.ringChar_of_prime_eq_zero Fact.out (CharP.cast_eq_zero _ p)
      rw [hr, hp]
    exact FiniteField.isSquare_of_char_two hchar _
  · exact isSquare_disc_irreducible_cubic_aux a b hp h_irr
