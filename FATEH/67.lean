import Mathlib

open Polynomial

private instance fact_seven_prime : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma P_eq_seven : (X^3 - 2 : Polynomial (ZMod 7)) = X^3 - C 2 := by simp [map_ofNat]

private lemma P_natDeg_seven : (X^3 - 2 : Polynomial (ZMod 7)).natDegree = 3 := by
  rw [P_eq_seven]; exact natDegree_X_pow_sub_C

private lemma P_monic_seven : (X^3 - 2 : Polynomial (ZMod 7)).Monic := by
  rw [P_eq_seven]; exact monic_X_pow_sub_C 2 (by norm_num)

private lemma P_no_root_seven : ∀ x : ZMod 7, ¬ ((X^3 - 2 : Polynomial (ZMod 7))).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_ofNat] at hx
  have h2 : x^3 = 2 := by linear_combination hx
  revert h2; fin_cases x <;> decide

private lemma P_irr_seven : Irreducible (X^3 - 2 : Polynomial (ZMod 7)) := by
  apply (P_monic_seven.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [P_natDeg_seven]; norm_num) (by rw [P_natDeg_seven])).mpr
  rw [Multiset.eq_zero_iff_forall_notMem]; intro x hx
  rw [mem_roots P_monic_seven.ne_zero] at hx; exact P_no_root_seven x hx

private instance fact_irr_seven : Fact (Irreducible (X^3 - 2 : Polynomial (ZMod 7))) :=
  ⟨P_irr_seven⟩

/--
Prove that the prime ideals of $\mathbb{F}_7[\alpha] \otimes_{\mathbb{F}_7} \mathbb{F}_7[\alpha]$ are principal, where $\alpha^3 = 2$.
-/
theorem isPrincipal_of_ideal_tensor_zMod_seven
    (p : Ideal (TensorProduct (ZMod 7) (AdjoinRoot (X ^ 3 - 2 : Polynomial (ZMod 7)))
    (AdjoinRoot (X ^ 3 - 2 : Polynomial (ZMod 7))))) [p.IsPrime] : p.IsPrincipal := by
  set K := AdjoinRoot (X^3 - 2 : Polynomial (ZMod 7)) with hK
  set R := TensorProduct (ZMod 7) K K with hR
  haveI : Module.Finite (ZMod 7) K := P_monic_seven.finite_adjoinRoot
  haveI : Module.Finite (ZMod 7) R := Module.Finite.tensorProduct _ _ _
  haveI : Finite R := Module.finite_of_finite (ZMod 7)
  haveI : IsArtinianRing R := isArtinian_of_finite
  haveI : Algebra.FormallyUnramified (ZMod 7) K :=
    Algebra.FormallyUnramified.of_isSeparable (ZMod 7) K
  haveI : Algebra.EssFiniteType (ZMod 7) K := inferInstance
  haveI : Algebra.FormallyUnramified K R := inferInstance
  haveI : Algebra.EssFiniteType K R := inferInstance
  haveI : IsReduced R := Algebra.FormallyUnramified.isReduced_of_field K _
  haveI : IsSemisimpleRing R := IsArtinianRing.isSemisimpleRing_of_isReduced R
  haveI : IsPrincipalIdealRing R := inferInstance
  exact IsPrincipalIdealRing.principal p
