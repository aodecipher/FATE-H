import Mathlib

open Polynomial

/--
Prove that $\frac{x^{p}-1}{x-1}$ is irreducible in $\mathbb{Z}[x].$
-/
theorem irreducible_X_pow_p_sub_one_div_X_sub_one (p : ℕ) [hp : Fact (Nat.Prime p)] :
    Irreducible (((Polynomial.X : ℤ[X]) ^ p - 1) /ₘ (Polynomial.X - 1)) := by
  have hmonic : ((Polynomial.X : ℤ[X]) - 1).Monic := by
    simpa using Polynomial.monic_X_sub_C (1 : ℤ)
  have hmul : Polynomial.cyclotomic p ℤ * (Polynomial.X - 1) = Polynomial.X ^ p - 1 :=
    Polynomial.cyclotomic_prime_mul_X_sub_one ℤ p
  have h : ((Polynomial.X : ℤ[X]) ^ p - 1) /ₘ (Polynomial.X - 1) = Polynomial.cyclotomic p ℤ := by
    rw [← hmul, mul_comm, Polynomial.mul_divByMonic_cancel_left _ hmonic]
  rw [h]
  exact Polynomial.cyclotomic.irreducible hp.out.pos
