import Mathlib

open Polynomial

/--
Show that $\mathbb{Z}[X]/(x^2+4)$ is not integrally closed.
-/
theorem not_isIntegrallyClosed_adjoinRoot_pow_two_add_four :
    ¬ IsIntegrallyClosed (AdjoinRoot (X ^ 2 + C 4 : ℤ[X])) := by
  have hmonic : (X ^ 2 + C 4 : ℤ[X]).Monic := Polynomial.monic_X_pow_add_C 4 two_ne_zero
  have hprime : Prime (X ^ 2 + C 4 : ℤ[X]) := by
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    by_contra h
    rw [Polynomial.Monic.not_irreducible_iff_exists_add_mul_eq_coeff hmonic
        (by norm_num : natDegree (X ^ 2 + C 4 : ℤ[X]) = 2)] at h
    obtain ⟨c₁, c₂, h1, h2⟩ := h
    norm_num [coeff_add, coeff_X_pow, coeff_C] at h1 h2
    nlinarith [sq_nonneg c₁, sq_nonneg c₂]
  haveI : IsDomain (AdjoinRoot (X ^ 2 + C 4 : ℤ[X])) := AdjoinRoot.isDomain_of_prime hprime
  haveI : CharZero (AdjoinRoot (X ^ 2 + C 4 : ℤ[X])) :=
    charZero_of_injective_algebraMap
      (AdjoinRoot.of.injective_of_degree_ne_zero (by norm_num))
  have hroot : (AdjoinRoot.root (X ^ 2 + C 4 : ℤ[X])) ^ 2 + 4 = 0 := by
    have h := AdjoinRoot.mk_eq_zero.mpr (dvd_refl (X ^ 2 + C 4 : ℤ[X]))
    simp only [map_add, map_pow, map_ofNat] at h
    exact h
  set R := AdjoinRoot (X ^ 2 + C 4 : ℤ[X])
  set K := FractionRing R
  set α := algebraMap R K (AdjoinRoot.root (X ^ 2 + C 4 : ℤ[X]))
  have hα4 : α ^ 2 + 4 = 0 := by
    have h := congrArg (algebraMap R K) hroot
    simp only [map_add, map_pow, map_ofNat, map_zero] at h
    exact h
  rw [isIntegrallyClosed_iff K]
  push_neg
  refine ⟨α / 2, ⟨X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, ?_⟩, ?_⟩
  · simp only [aeval_add, aeval_pow, aeval_X, aeval_one]
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2ne]
    linarith [hα4]
  · intro y hy
    have hIsFrac := IsFractionRing.injective R K
    have h2y : 2 * (algebraMap R K y) = α := by
      rw [← hy]; ring
    obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective y
    have hmk0 : AdjoinRoot.mk (X ^ 2 + C 4 : ℤ[X]) (X - 2 * g) = 0 := by
      have : AdjoinRoot.mk (X ^ 2 + C 4 : ℤ[X]) X = AdjoinRoot.root _ := rfl
      rw [map_sub, map_mul, map_ofNat, this, hg]
      have hinj := IsFractionRing.injective R K
      apply hinj
      push_cast [map_mul, map_ofNat, map_sub]
      linarith [h2y]
    rw [AdjoinRoot.mk_eq_zero] at hmk0
    obtain ⟨k, hk⟩ := hmk0
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) hk
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
               Polynomial.map_pow, Polynomial.map_add, Polynomial.map_ofNat,
               Polynomial.map_C, show (2 : ZMod 2) = 0 from by decide,
               show (4 : ZMod 2) = 0 from by decide,
               zero_mul, sub_zero, zero_add] at hmap
    have hdvd : (X : (ZMod 2)[X]) ∣ X ^ 2 := ⟨k.map (Int.castRingHom (ZMod 2)), hmap.symm⟩
    have hnd := Polynomial.natDegree_le_of_dvd hdvd X_ne_zero
    simp [natDegree_X_pow, natDegree_X] at hnd
