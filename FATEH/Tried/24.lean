import Mathlib

/--
Prove that $\mathbb{Q}/\mathbb{Z}$ has no proper subgroups of finite index.
-/
theorem eq_top_of_finiteIndex (H : AddSubgroup (ℚ ⧸ (Int.castAddHom ℚ).range)) (h_fin : H.FiniteIndex) :
    H = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro g
  have hn : H.index ≠ 0 := h_fin.index_ne_zero
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective g
  have hn' : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have key : H.index • (QuotientAddGroup.mk (q / H.index) :
      ℚ ⧸ (Int.castAddHom ℚ).range) = QuotientAddGroup.mk q := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ q hn']
  rw [← key]
  exact AddSubgroup.nsmul_index_mem H _
