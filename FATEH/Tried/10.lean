import Mathlib

/--
Prove that the last two digits of $3^{3^{100}} is 03.
-/
theorem three_pow_three_pow_mod_100 : 3 ^ (3 ^ 100) % 100 = 3 := by
  have h2 : 3 ^ 40 % 100 = 1 := by native_decide
  -- abstract 3^100 to avoid kernel-level numeric expansion
  suffices H : ∀ N : ℕ, N % 40 = 1 → 3 ^ N % 100 = 3 by
    exact H (3 ^ 100) (by native_decide)
  intro N hN
  have hdec : N = 40 * (N / 40) + 1 := by
    have h := Nat.div_add_mod N 40
    omega
  rw [hdec, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, h2, one_pow]
  rfl
