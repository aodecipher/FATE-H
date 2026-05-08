import Mathlib

/--
If $R$ is a valuation ring, then an $R$-module $A$ is torsion-free if it is flat.
-/
theorem noZeroSMulDivisors_of_flat {R A : Type} [CommRing R] [IsDomain R] [ValuationRing R] [AddCommGroup A]
    [Module R A] [Module.Flat R A] : NoZeroSMulDivisors R A := by
  letI : IsBezout R := (ValuationRing.iff_local_bezout_domain.mp ‹_›).2
  have htf : Module.IsTorsionFree R A := by
    rw [Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mp inferInstance
  constructor
  intro c x h
  by_cases hc : c = 0
  · left; exact hc
  · right
    exact htf.isSMulRegular (IsRegular.of_ne_zero hc) (h.trans (smul_zero c).symm)
