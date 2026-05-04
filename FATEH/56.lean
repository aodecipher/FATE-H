import Mathlib

open Polynomial

/--
Prove that for $n$ odd, $n>1$, $\Phi_{2n}(x) = \Phi_n(-x)$, where $\Phi_n$ is the $n$th
cyclotomic polynomial over $\mathbb{Q}$.
-/
theorem cyclotomic_two_mul_eq_cyclotomic_comp_neg {n : ℕ} (hn : Odd n) (hn' : 1 < n) :
    Polynomial.cyclotomic (2 * n) ℚ = (Polynomial.cyclotomic n ℚ).comp (-X) := by
  have hn_pos : 0 < n := by omega
  have h2n_pos : 0 < 2 * n := by omega
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn_ge : 2 < n := by rcases hn with ⟨k, rfl⟩; omega
  have hphi_even : Even (Nat.totient n) := Nat.totient_even hn_ge
  have hphi_eq : Nat.totient (2 * n) = Nat.totient n := Nat.totient_two_mul_of_odd hn
  -- Pick a primitive n-th root in ℂ.
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn_ne
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ_def
  -- `-ζ` is a primitive `2n`-th root of unity (using orders and coprimality with 2).
  have hord_neg : orderOf (-1 : ℂ) = 2 :=
    IsPrimitiveRoot.iff_orderOf.mp
      (IsPrimitiveRoot.neg_one (R := ℂ) 0 (by norm_num : (0 : ℕ) ≠ 2))
  have hord_zeta : orderOf ζ = n := IsPrimitiveRoot.iff_orderOf.mp hζ
  have hcom : Commute (-1 : ℂ) ζ := Commute.all _ _
  have hcop : (orderOf (-1 : ℂ)).Coprime (orderOf ζ) := by
    rw [hord_neg, hord_zeta]; exact hn.coprime_two_left
  have hnegζ : IsPrimitiveRoot (-ζ) (2 * n) := by
    rw [IsPrimitiveRoot.iff_orderOf, show (-ζ : ℂ) = (-1) * ζ from by ring,
        Commute.orderOf_mul_eq_mul_orderOf_of_coprime hcom hcop, hord_neg, hord_zeta]
  -- Express both cyclotomic polynomials as minimal polynomials.
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral hn_pos).tower_top
  have hint_neg : IsIntegral ℚ (-ζ) := hint.neg
  have hmonic : (minpoly ℚ ζ).Monic := minpoly.monic hint
  have hmonic_neg : (minpoly ℚ (-ζ)).Monic := minpoly.monic hint_neg
  have hcyc_n_eq : cyclotomic n ℚ = minpoly ℚ ζ := cyclotomic_eq_minpoly_rat hζ hn_pos
  have hcyc_2n_eq : cyclotomic (2 * n) ℚ = minpoly ℚ (-ζ) :=
    cyclotomic_eq_minpoly_rat hnegζ h2n_pos
  -- natDegree facts.
  have hnatdeg_negX : (-X : ℚ[X]).natDegree = 1 := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
  have hnatdeg_minpoly : (minpoly ℚ ζ).natDegree = Nat.totient n := by
    rw [← hcyc_n_eq, natDegree_cyclotomic]
  have hnatdeg_minpoly_neg : (minpoly ℚ (-ζ)).natDegree = Nat.totient n := by
    rw [← hcyc_2n_eq, natDegree_cyclotomic, hphi_eq]
  have hnatdeg_comp : ((minpoly ℚ ζ).comp (-X)).natDegree = Nat.totient n := by
    rw [Polynomial.natDegree_comp, hnatdeg_negX, hnatdeg_minpoly, mul_one]
  -- `(minpoly ℚ ζ).comp (-X)` is monic since `Nat.totient n` is even.
  have hcomp_monic : ((minpoly ℚ ζ).comp (-X)).Monic := by
    show ((minpoly ℚ ζ).comp (-X)).leadingCoeff = 1
    rw [Polynomial.comp_neg_X_leadingCoeff_eq, hmonic.leadingCoeff, mul_one, hnatdeg_minpoly]
    exact hphi_even.neg_one_pow
  -- `-ζ` is a root of `(minpoly ℚ ζ).comp (-X)`.
  have hcomp_aeval : (Polynomial.aeval (-ζ : ℂ)) ((minpoly ℚ ζ).comp (-X)) = 0 := by
    rw [Polynomial.aeval_comp]
    have h₁ : (Polynomial.aeval (-ζ : ℂ)) (-X : ℚ[X]) = ζ := by simp
    rw [h₁, minpoly.aeval]
  have hdvd : minpoly ℚ (-ζ) ∣ (minpoly ℚ ζ).comp (-X) := minpoly.dvd ℚ _ hcomp_aeval
  -- Conclude using monic + divisibility + equal natDegrees.
  rw [hcyc_2n_eq, hcyc_n_eq]
  exact (eq_of_monic_of_dvd_of_natDegree_le hmonic_neg hcomp_monic hdvd
    (by rw [hnatdeg_comp, hnatdeg_minpoly_neg])).symm
