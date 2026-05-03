import Mathlib

/--
Suppose \( G \) is a group and \( H \) is a maximal subgroup of \( G \). Show that either \( Z(G)
\leq H \) or \( [G,G] \leq H \). (A maximal subgroup contains either the center or the commutator
 subgroup.)
-/
theorem center_le_or_commutator_le_of_isCoatom {G : Type} [Group G] (H : Subgroup G)
    (h : IsCoatom H) : Subgroup.center G ≤ H ∨ commutator G ≤ H := by
  by_cases hZ : Subgroup.center G ≤ H
  · exact Or.inl hZ
  refine Or.inr ?_
  -- Pick z ∈ Z(G) with z ∉ H, then maximality gives H ⊔ Z(G) = ⊤.
  obtain ⟨z, hzZ, hzH⟩ := SetLike.not_le_iff_exists.mp hZ
  have hsup : H ⊔ Subgroup.center G = ⊤ := by
    apply h.2
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    exact hzH ((heq ▸ Subgroup.mem_sup_right hzZ : z ∈ H))
  -- Show every commutator [a, b] lies in H.
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  have ha : a ∈ H ⊔ Subgroup.center G := hsup.symm ▸ Subgroup.mem_top a
  have hb : b ∈ H ⊔ Subgroup.center G := hsup.symm ▸ Subgroup.mem_top b
  rw [Subgroup.mem_sup_of_normal_right] at ha hb
  obtain ⟨h₁, hh₁, z₁, hz₁, rfl⟩ := ha
  obtain ⟨h₂, hh₂, z₂, hz₂, rfl⟩ := hb
  have c₁ : ∀ g : G, g * z₁ = z₁ * g := Subgroup.mem_center_iff.mp hz₁
  have c₂ : ∀ g : G, g * z₂ = z₂ * g := Subgroup.mem_center_iff.mp hz₂
  have key : ⁅h₁ * z₁, h₂ * z₂⁆ = ⁅h₁, h₂⁆ := by
    show (h₁ * z₁) * (h₂ * z₂) * (h₁ * z₁)⁻¹ * (h₂ * z₂)⁻¹ = h₁ * h₂ * h₁⁻¹ * h₂⁻¹
    rw [mul_inv_rev, mul_inv_rev]
    calc h₁ * z₁ * (h₂ * z₂) * (z₁⁻¹ * h₁⁻¹) * (z₂⁻¹ * h₂⁻¹)
        = h₁ * (z₁ * h₂) * z₂ * z₁⁻¹ * h₁⁻¹ * z₂⁻¹ * h₂⁻¹ := by group
      _ = h₁ * (h₂ * z₁) * z₂ * z₁⁻¹ * h₁⁻¹ * z₂⁻¹ * h₂⁻¹ := by rw [← c₁ h₂]
      _ = h₁ * h₂ * (z₁ * z₂) * z₁⁻¹ * h₁⁻¹ * z₂⁻¹ * h₂⁻¹ := by group
      _ = h₁ * h₂ * (z₂ * z₁) * z₁⁻¹ * h₁⁻¹ * z₂⁻¹ * h₂⁻¹ := by rw [← c₁ z₂]
      _ = h₁ * h₂ * z₂ * h₁⁻¹ * z₂⁻¹ * h₂⁻¹ := by group
      _ = h₁ * h₂ * (z₂ * h₁⁻¹) * z₂⁻¹ * h₂⁻¹ := by group
      _ = h₁ * h₂ * (h₁⁻¹ * z₂) * z₂⁻¹ * h₂⁻¹ := by rw [← c₂ h₁⁻¹]
      _ = h₁ * h₂ * h₁⁻¹ * h₂⁻¹ := by group
  rw [key]
  exact H.mul_mem (H.mul_mem (H.mul_mem hh₁ hh₂) (H.inv_mem hh₁)) (H.inv_mem hh₂)
