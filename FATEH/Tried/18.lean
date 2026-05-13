import Mathlib

open MvPolynomial

/--
Prove that \( x^2 + y^2 - 1 \) is irreducible in \( \mathbb{Q}[x, y] \).
-/
theorem irreducible_pow_two_add_pow_two_sub_one :
    Irreducible ((X 0) ^ 2 + (X 1) ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) := by
  set f : MvPolynomial (Fin 2) ℚ := (X 0) ^ 2 + (X 1) ^ 2 - 1 with hf_def
  let e : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
    finSuccEquiv ℚ 1
  set p : Polynomial (MvPolynomial (Fin 1) ℚ) :=
    Polynomial.X ^ 2 + Polynomial.C ((X 0) ^ 2 - 1) with hp_def
  have heq : e f = p := by
    show (finSuccEquiv ℚ 1) f = p
    rw [hf_def, hp_def]
    rw [map_sub, map_add, map_pow, map_pow, map_one, finSuccEquiv_X_zero,
        show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_X_succ]
    rw [show Polynomial.C ((X 0 : MvPolynomial (Fin 1) ℚ)^2 - 1) =
          Polynomial.C (X 0)^2 - 1 from by rw [map_sub, map_pow, map_one]]
    ring
  have hf_eq : f = e.symm p := by
    rw [← heq]
    exact (e.symm_apply_apply _).symm
  rw [hf_eq]
  refine (MulEquiv.irreducible_iff e.symm.toRingEquiv.toMulEquiv).mpr ?_
  -- Now show Irreducible p
  have hmonic : p.Monic := by
    rw [hp_def]
    exact Polynomial.monic_X_pow_add_C _ (by decide)
  have hdeg : p.natDegree = 2 := by
    rw [hp_def]
    exact Polynomial.natDegree_X_pow_add_C
  by_contra hne
  rw [Polynomial.Monic.not_irreducible_iff_exists_add_mul_eq_coeff hmonic hdeg] at hne
  obtain ⟨c1, c2, h1', h2'⟩ := hne
  have hc0 : p.coeff 0 = (X 0) ^ 2 - 1 := by
    rw [hp_def, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]; simp
  have hc1 : p.coeff 1 = 0 := by
    rw [hp_def, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]; simp
  rw [hc0] at h1'
  rw [hc1] at h2'
  -- h1' : (X 0)^2 - 1 = c1 * c2
  -- h2' : 0 = c1 + c2
  have h_c2 : c2 = -c1 := by linear_combination -h2'
  rw [h_c2] at h1'
  -- h1' : (X 0)^2 - 1 = c1 * -c1
  have hsq : c1 ^ 2 = 1 - (X 0) ^ 2 := by linear_combination h1'
  have hev := congr_arg (eval (fun _ : Fin 1 => (2 : ℚ))) hsq
  rw [map_pow, map_sub, map_one, map_pow, eval_X] at hev
  -- hev : (eval _ c1)^2 = 1 - 2^2 = -3
  nlinarith [sq_nonneg (eval (fun _ : Fin 1 => (2 : ℚ)) c1)]
