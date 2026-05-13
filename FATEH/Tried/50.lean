import Mathlib

open MvPolynomial Ideal

/-- ℤ is a Jacobson ring: every prime ideal equals its Jacobson radical. -/
private theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  rcases Ideal.isPrime_int_iff.mp hP with rfl | ⟨p, hp_prime, rfl⟩
  · -- ⊥.jacobson = ⊥: any nonzero integer is missed by some maximal ideal (p) with p > |n|.
    apply le_antisymm _ Ideal.le_jacobson
    intro n hn
    rw [Ideal.mem_bot]
    by_contra hne
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
    have hmax : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have hmem : n ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ) :=
      Submodule.mem_sInf.mp hn _ ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hmem
    have : p ≤ n.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (by simpa using Int.natAbs_dvd_natAbs.mpr hmem)
    omega
  · haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
    haveI : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    exact Ideal.jacobson_eq_self_of_isMaximal

/--
Let $m$ be a maximal ideal of $\mathbb{Z}[x_1, \dots, x_n]$ and $F = \mathbb{Z}[x_1, \dots, x_n]
/m$. Show that $F$ cannot have characteristic $0$.
-/
theorem not_charZero_mvPolynomial_quot {n : ℕ} (m : Ideal (MvPolynomial (Fin n) ℤ))
    [hm : m.IsMaximal] : ¬ CharZero (MvPolynomial (Fin n) ℤ ⧸ m) := by
  intro hCZ
  letI : Field (MvPolynomial (Fin n) ℤ ⧸ m) := Ideal.Quotient.field m
  haveI : IsJacobsonRing ℤ := int_isJacobsonRing
  -- F is finitely generated as a ℤ-algebra (quotient of a polynomial ring), and a field over a
  -- Jacobson base ring, so F is a finite ℤ-module — hence integral over ℤ.
  haveI : Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing ℤ _
  haveI : Algebra.IsIntegral ℤ (MvPolynomial (Fin n) ℤ ⧸ m) :=
    Algebra.IsIntegral.of_finite ℤ _
  -- Then (1/2 : F) is integral over ℤ, hence so is (1/2 : ℚ) — but ℤ is integrally closed in ℚ,
  -- forcing 1/2 ∈ ℤ, a contradiction.
  have hu_int : IsIntegral ℤ ((1/2 : ℚ) : MvPolynomial (Fin n) ℤ ⧸ m) :=
    Algebra.IsIntegral.isIntegral _
  have hQ_int : IsIntegral ℤ ((1/2 : ℚ)) :=
    (IsIntegral.ratCast_iff (α := MvPolynomial (Fin n) ℤ ⧸ m)).mp hu_int
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hQ_int
  simp at hk
  have hQ : 2 * (k : ℚ) = 1 := by
    have := congrArg (· * (2 : ℚ)) hk
    simp at this
    linarith
  have hkk : 2 * k = 1 := by exact_mod_cast hQ
  omega
