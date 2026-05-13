import Mathlib

open DihedralGroup

namespace nonempty_mulAut_dihedralGroup_four_aux

/-- Action of `DihedralGroup 4` on itself by automorphisms. The element `r k` acts by
fixing rotations and shifting `sr m ↦ sr (m + k)`. The element `sr k` acts by negating
rotations and sending `sr m ↦ sr (-m - k)`. -/
def act : DihedralGroup 4 → DihedralGroup 4 → DihedralGroup 4
  | .r _, .r m => .r m
  | .r k, .sr m => .sr (m + k)
  | .sr _, .r m => .r (-m)
  | .sr k, .sr m => .sr (-m - k)

lemma act_one (x : DihedralGroup 4) : act 1 x = x := by
  rcases x with m | m
  · rfl
  · show DihedralGroup.sr (m + 0) = DihedralGroup.sr m
    rw [add_zero]

lemma act_mul (g x y : DihedralGroup 4) : act g (x * y) = act g x * act g y := by
  rcases g with k | k <;> rcases x with i | i <;> rcases y with j | j <;> simp [act] <;> ring

lemma act_assoc (g h x : DihedralGroup 4) : act (g * h) x = act g (act h x) := by
  rcases g with a | a <;> rcases h with b | b <;> rcases x with m | m <;> simp [act] <;> ring

/-- The automorphism of `DihedralGroup 4` associated to an element `g`. -/
def autOf (g : DihedralGroup 4) : MulAut (DihedralGroup 4) where
  toFun := act g
  invFun := act g⁻¹
  left_inv x := by
    have := (act_assoc g⁻¹ g x).symm
    simp [inv_mul_cancel, act_one] at this
    exact this
  right_inv x := by
    have := (act_assoc g g⁻¹ x).symm
    simp [mul_inv_cancel, act_one] at this
    exact this
  map_mul' x y := act_mul g x y

/-- `autOf` as a monoid homomorphism. -/
def autOfHom : DihedralGroup 4 →* MulAut (DihedralGroup 4) where
  toFun := autOf
  map_one' := by
    apply MulEquiv.toEquiv_injective
    apply Equiv.ext
    intro x
    exact act_one x
  map_mul' g h := by
    apply MulEquiv.toEquiv_injective
    apply Equiv.ext
    intro x
    exact act_assoc g h x

lemma autOfHom_injective : Function.Injective autOfHom := by
  intro g h hgh
  have hev : act g = act h := by
    funext x
    have : (autOf g).toFun x = (autOf h).toFun x := by
      rw [show autOf g = autOf h from hgh]
    exact this
  have hr1 : act g (.r 1) = act h (.r 1) := by rw [hev]
  have hsr0 : act g (.sr 0) = act h (.sr 0) := by rw [hev]
  rcases g with a | a <;> rcases h with b | b <;>
    simp [act, DihedralGroup.r.injEq, DihedralGroup.sr.injEq] at hr1 hsr0
  · -- r a, r b: hsr0 : a = b
    rw [hsr0]
  · -- r a, sr b: hr1 : (1 : ZMod 4) = -1, contradiction
    exact absurd hr1 (by decide)
  · -- sr a, r b: hr1 : (-1 : ZMod 4) = 1, contradiction
    exact absurd hr1 (by decide)
  · -- sr a, sr b: hsr0 : a = b (after neg_inj simplification)
    rw [hsr0]

end nonempty_mulAut_dihedralGroup_four_aux

/--
Let $D_8$ be the dihedral group with $8$ elements. Prove that $\mathrm{Aut}(D_8) \cong D_8$.
-/
theorem nonempty_mulAut_dihedralGroup_four : Nonempty (MulAut (DihedralGroup 4) ≃* DihedralGroup 4) := by
  classical
  have hcard_dg : Fintype.card (DihedralGroup 4) = 8 := by
    rw [DihedralGroup.card]
  have hcard_aut : Fintype.card (MulAut (DihedralGroup 4)) = 8 := by
    native_decide
  have hcard_eq : Fintype.card (DihedralGroup 4) = Fintype.card (MulAut (DihedralGroup 4)) := by
    rw [hcard_dg, hcard_aut]
  have hbij : Function.Bijective nonempty_mulAut_dihedralGroup_four_aux.autOfHom :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨nonempty_mulAut_dihedralGroup_four_aux.autOfHom_injective, hcard_eq⟩
  exact ⟨(MulEquiv.ofBijective nonempty_mulAut_dihedralGroup_four_aux.autOfHom hbij).symm⟩
