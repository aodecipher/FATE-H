import Mathlib

open Polynomial
/--
Let \( E \) be a field of characteristic zero. Consider a prime \( q \) and an element \( b
\in E^\times \) that isn’t a \( q \)-th power. Let \( E' = E(a) \) with \( a^q = b \). Show that
\( X^q - b \) is reducible over \( E \) if and only if \( [E' : E] < q \)
-/
theorem not_irreducible_iff_finrank_lt {E E': Type} [Field E] [CharZero E] [Field E'] [Algebra E E'] {q : ℕ}
    [Fact q.Prime] {b : E} (hb : b ≠ 0) (not_pow : ∀ c : E, c ^ q ≠ b) {a : E'}
    (ha : a ^ q = algebraMap E E' b) (haE : ⊤ = IntermediateField.adjoin E {a}) :
    ¬ Irreducible (X ^ q - C b) ↔ Module.finrank E E' < q := by
  -- With `not_pow`, X^q - C b is irreducible (Kummer), so finrank E E' = q.
  -- Both sides of the iff are then False.
  have hirr : Irreducible (X ^ q - C b) :=
    X_pow_sub_C_irreducible_of_prime Fact.out not_pow
  have hqne : q ≠ 0 := Nat.Prime.ne_zero Fact.out
  have hroot : aeval a (X ^ q - C b) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, ha, sub_self]
  have hmonic : (X ^ q - C b).Monic := Polynomial.monic_X_pow_sub_C b hqne
  have hminpoly : minpoly E a = X ^ q - C b :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm
  have hint : IsIntegral E a := ⟨X ^ q - C b, hmonic, hroot⟩
  have hfinrank : Module.finrank E E' = q := by
    have h1 : Module.finrank E E' = Module.finrank E (⊤ : IntermediateField E E') :=
      IntermediateField.finrank_top'.symm
    rw [h1, haE, IntermediateField.adjoin.finrank hint, hminpoly,
        Polynomial.natDegree_X_pow_sub_C]
  refine ⟨fun h => absurd hirr h, fun h => ?_⟩
  rw [hfinrank] at h
  exact absurd h (lt_irrefl q)
