import Mathlib

open MatrixGroups Matrix

namespace SL2F3Aux

private instance : DecidableEq SL(2, ZMod 3) := Subtype.instDecidableEq

/-- The four standard representatives of the points of `ℙ¹(𝔽₃)`. -/
private def points : Fin 4 → (Fin 2 → ZMod 3) :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]

/-- Classify a vector in `𝔽₃²` by its projective class (junk value at zero). -/
private def classify (v : Fin 2 → ZMod 3) : Fin 4 :=
  if v 1 = 0 then 0
  else if v 0 = 0 then 1
  else if v 0 = v 1 then 2
  else 3

/-- The action of `SL(2, 𝔽₃)` on `ℙ¹(𝔽₃)` encoded as `Fin 4`. -/
private def act (M : SL(2, ZMod 3)) (i : Fin 4) : Fin 4 :=
  classify (M.1 *ᵥ points i)

/-- The action of a single matrix as a permutation of `Fin 4`. -/
private def actPerm (M : SL(2, ZMod 3)) : Equiv.Perm (Fin 4) where
  toFun := act M
  invFun := act M⁻¹
  left_inv i := by
    have h : ∀ (M : SL(2, ZMod 3)) (i : Fin 4), act M⁻¹ (act M i) = i := by decide
    exact h _ _
  right_inv i := by
    have h : ∀ (M : SL(2, ZMod 3)) (i : Fin 4), act M (act M⁻¹ i) = i := by decide
    exact h _ _

@[simp] private lemma actPerm_apply (M : SL(2, ZMod 3)) (i : Fin 4) :
    actPerm M i = act M i := rfl

/-- The induced group homomorphism `SL(2, 𝔽₃) →* S₄`. -/
private def actHom : SL(2, ZMod 3) →* Equiv.Perm (Fin 4) where
  toFun := actPerm
  map_one' := by
    apply Equiv.ext; intro i
    show act 1 i = i
    revert i; decide
  map_mul' M N := by
    apply Equiv.ext; intro i
    show act (M * N) i = act M (act N i)
    have h : ∀ M N : SL(2, ZMod 3), act (M * N) = act M ∘ act N := by decide
    rw [h]; rfl

private lemma actHom_mem_alt (M : SL(2, ZMod 3)) :
    actHom M ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  show Equiv.Perm.sign (actPerm M) = 1
  revert M; decide

/-- The induced homomorphism into `A₄`. -/
private def actAltHom : SL(2, ZMod 3) →* alternatingGroup (Fin 4) :=
  actHom.codRestrict _ actHom_mem_alt

private lemma actAltHom_ker_eq_center :
    actAltHom.ker = Subgroup.center SL(2, ZMod 3) := by
  ext M
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  have h1 : actAltHom M = 1 ↔ actHom M = 1 := by
    rw [Subtype.ext_iff]; exact Iff.rfl
  have h2 : actHom M = 1 ↔ act M = id := by
    constructor
    · intro h
      funext i
      have : (actHom M) i = (1 : Equiv.Perm (Fin 4)) i := by rw [h]
      simpa using this
    · intro h
      apply Equiv.ext; intro i
      show actPerm M i = i
      simp [actPerm_apply]
      exact congrFun h i
  rw [h1, h2]
  have key : ∀ M : SL(2, ZMod 3),
      (act M = id) ↔ (∀ g : SL(2, ZMod 3), g * M = M * g) := by decide
  exact key M

end SL2F3Aux

/--
Prove that \( SL_2(\mathbb{F}_3) / Z(SL_2(\mathbb{F}_3)) \le A_4 \).
-/
theorem exists_sl_quot_center_monoidHom_alternatingGroup :
    ∃ φ : SL(2,ZMod 3) ⧸ Subgroup.center SL(2,ZMod 3) →* alternatingGroup (Fin 4),
    Function.Injective φ := by
  have hker : Subgroup.center SL(2, ZMod 3) ≤ SL2F3Aux.actAltHom.ker := by
    rw [SL2F3Aux.actAltHom_ker_eq_center]
  refine ⟨QuotientGroup.lift _ SL2F3Aux.actAltHom hker, ?_⟩
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [QuotientGroup.eq_one_iff]
  rw [QuotientGroup.lift_mk] at hx
  rw [← SL2F3Aux.actAltHom_ker_eq_center, MonoidHom.mem_ker]
  exact hx
