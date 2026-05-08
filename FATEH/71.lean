import Mathlib

open Polynomial

/--
Prove that $k[x,y]$ is not a Dedekind ring.
-/
theorem not_isDedekindRing_mvPolynomial_fin_two {k : Type} [Field k] :
    ¬ IsDedekindRing (MvPolynomial (Fin 2) k) := by
  intro h
  haveI hdl : Ring.DimensionLEOne (MvPolynomial (Fin 2) k) := h.toDimensionLEOne
  haveI hbot : (⊥ : Ideal (MvPolynomial (Fin 2) k)).IsPrime := Ideal.isPrime_bot
  have hkle : Ring.KrullDimLE 1 (MvPolynomial (Fin 2) k) := by
    rw [Ring.krullDimLE_one_iff_of_isPrime_bot]
    exact fun I hI hprime => hdl.maximalOfPrime hI hprime
  have hineq : ringKrullDim (MvPolynomial (Fin 2) k) ≤ 1 := Ring.krullDimLE_iff.mp hkle
  have heq : ringKrullDim (MvPolynomial (Fin 2) k) = 2 := by
    have h1 : ringKrullDim (MvPolynomial (Fin 2) k) = ringKrullDim k + ↑(Nat.card (Fin 2)) :=
      MvPolynomial.ringKrullDim_of_isNoetherianRing
    have hf : ringKrullDim k = 0 := ringKrullDim_eq_zero_of_isField (Field.toIsField k)
    rw [h1, hf, Nat.card_fin]
    norm_num
  rw [heq] at hineq
  norm_num at hineq
