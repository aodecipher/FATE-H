import Mathlib

open Subgroup

/--
Let $G$ be a group and let $K\subseteq H$ be subgroups of $G$ with $K \lhd H$.
	If $H \lhd G$ and $C_H(K)=1$, prove that $H$ centralizes $C_G(K)$.
-/
theorem le_centralizer_centralizer_of_centralizer_eq_bot {G : Type} [Group G] (H K : Subgroup G)
    [H.Normal] (h1 : K ≤ H) [(K.subgroupOf H).Normal]
    (h2 : Subgroup.centralizer (K.subgroupOf H) = (⊥ : Subgroup H)) :
    H ≤ Subgroup.centralizer (Subgroup.centralizer (K : Set G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro c hc
  rw [Subgroup.mem_centralizer_iff] at hc
  -- Let x = h⁻¹ c⁻¹ h c. Show x = 1 by showing x ∈ C_H(K) = ⊥.
  -- Step 1: x ∈ H
  have hxH : h⁻¹ * c⁻¹ * h * c ∈ H := by
    have hconj : c⁻¹ * h * c ∈ H := by
      have := ‹H.Normal›.conj_mem h hh c⁻¹
      rwa [inv_inv] at this
    have eq : h⁻¹ * c⁻¹ * h * c = h⁻¹ * (c⁻¹ * h * c) := by group
    rw [eq]
    exact H.mul_mem (H.inv_mem hh) hconj
  -- Step 2: ⟨x, hxH⟩ ∈ centralizer (K.subgroupOf H)
  have hxC : (⟨h⁻¹ * c⁻¹ * h * c, hxH⟩ : H) ∈
      Subgroup.centralizer ((K.subgroupOf H) : Set H) := by
    rw [Subgroup.mem_centralizer_iff]
    rintro ⟨k, hkH⟩ hkmem
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hkmem
    -- hkmem : k ∈ K
    apply Subtype.ext
    change k * (h⁻¹ * c⁻¹ * h * c) = (h⁻¹ * c⁻¹ * h * c) * k
    have hk1K : h * k * h⁻¹ ∈ K := by
      have hk' : (⟨k, hkH⟩ : H) ∈ K.subgroupOf H := Subgroup.mem_subgroupOf.mpr hkmem
      have hconj := ‹(K.subgroupOf H).Normal›.conj_mem ⟨k, hkH⟩ hk' ⟨h, hh⟩
      rwa [Subgroup.mem_subgroupOf] at hconj
    have hCck : Commute c k := (hc k hkmem).symm
    have hCck1 : Commute c (h * k * h⁻¹) := (hc _ hk1K).symm
    have hCck1' : Commute c⁻¹ (h * k * h⁻¹) := hCck1.inv_left
    -- Key calculation:
    have step1 : k * h⁻¹ * c⁻¹ * h = h⁻¹ * c⁻¹ * h * k := by
      calc k * h⁻¹ * c⁻¹ * h
          = h⁻¹ * (h * k * h⁻¹) * c⁻¹ * h := by group
        _ = h⁻¹ * ((h * k * h⁻¹) * c⁻¹) * h := by group
        _ = h⁻¹ * (c⁻¹ * (h * k * h⁻¹)) * h := by rw [← hCck1']
        _ = h⁻¹ * c⁻¹ * h * k := by group
    calc k * (h⁻¹ * c⁻¹ * h * c)
        = k * h⁻¹ * c⁻¹ * h * c := by group
      _ = (h⁻¹ * c⁻¹ * h * k) * c := by rw [step1]
      _ = h⁻¹ * c⁻¹ * h * (k * c) := by group
      _ = h⁻¹ * c⁻¹ * h * (c * k) := by rw [hCck]
      _ = (h⁻¹ * c⁻¹ * h * c) * k := by group
  -- Step 3: x = 1
  rw [h2, Subgroup.mem_bot] at hxC
  have hx_eq : h⁻¹ * c⁻¹ * h * c = 1 := by
    have : (⟨h⁻¹ * c⁻¹ * h * c, hxH⟩ : H).val = (1 : H).val := congrArg _ hxC
    simpa using this
  -- Step 4: From x = 1, conclude c * h = h * c
  have eq1 : c⁻¹ * h * c = h := by
    have lhs : h * (h⁻¹ * c⁻¹ * h * c) = c⁻¹ * h * c := by group
    rw [hx_eq, mul_one] at lhs
    exact lhs.symm
  have eq2 : h * c = c * h := by
    have lhs : c * (c⁻¹ * h * c) = h * c := by group
    rw [eq1] at lhs
    exact lhs
  exact eq2.symm
