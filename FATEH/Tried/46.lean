import Mathlib

open IntermediateField
/--
Let \( \alpha \) be a non-zero complex number such that \( \alpha + \alpha^{-1} \) is contained
in a quadratic number field. Let \( L \) be the normal closure of \( \mathbb{Q}(\alpha) \). Show
that \( [L : \mathbb{Q}] \) divides \( 8 \).
-/
theorem finrank_dvd_eight_of_add_inv_eq_algebraMap {α : ℂ} {K L : Type} [Field K] [NumberField K]
    [Algebra K ℂ] (hk : Module.finrank ℚ K = 2) {a : K} (h : α + α⁻¹ = algebraMap K ℂ a)
    [Field L] [Algebra ℚ L] [IsNormalClosure ℚ ℚ⟮a⟯ L] : Module.finrank ℚ L ∣ 8 := by
  haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hk⟩
  haveI : Normal ℚ K := inferInstance
  haveI : Nonempty ((ℚ⟮a⟯ : IntermediateField ℚ K) →ₐ[ℚ] K) := ⟨(ℚ⟮a⟯ : IntermediateField ℚ K).val⟩
  let M : IntermediateField ℚ K := IntermediateField.normalClosure ℚ (ℚ⟮a⟯ : IntermediateField ℚ K) K
  have e : L ≃ₐ[ℚ] (M : Type) := IsNormalClosure.equiv (K := (ℚ⟮a⟯ : IntermediateField ℚ K))
  have heq : Module.finrank ℚ L = Module.finrank ℚ M :=
    LinearEquiv.finrank_eq e.toLinearEquiv
  rw [heq]
  have hM_dvd : Module.finrank ℚ M ∣ Module.finrank ℚ K := by
    have h := IntermediateField.finrank_dvd_of_le_right (F := M) (E := ⊤) le_top
    rwa [IntermediateField.finrank_top'] at h
  rw [hk] at hM_dvd
  exact dvd_trans hM_dvd (by norm_num)
