import Mathlib

open Polynomial

/--
Let $K$ be the splitting field of a irreducible quintic polynomial $f(x) \in \mathbb{Q} [x]$
and let $\{\alpha_1, \dots, \alpha_5\}$ be zeros of $f(x)$ in $K$. Show that if $\mathbb{Q}
(\alpha_1, \alpha_2, \alpha_3) \neq K$, then $\\mathrm{Gal}(K/\mathbb{Q}) \cong S_5$.
-/
theorem nonempty_gal_mulEquiv_perm_fin_five {f : ℚ[X]} {K : Type} [Field K] [Algebra ℚ K]
    [IsSplittingField ℚ K f] (hf1 : Irreducible f) (hf2 : f.natDegree = 5) (a₁ a₂ a₃ : K)
    (ha1 : a₁ ∈ rootSet f K ∧ a₂ ∈ rootSet f K ∧ a₃ ∈ rootSet f K)
    (ha2 : a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₃ ≠ a₁)
    (h : IntermediateField.adjoin ℚ {a₁, a₂, a₃} ≠ ⊤) :
    Nonempty (f.Gal ≃* (Equiv.Perm <| Fin 5)) := by
  classical
  obtain ⟨ha1₁, ha1₂, ha1₃⟩ := ha1
  obtain ⟨hne12, hne23, hne31⟩ := ha2
  have hp5 : Nat.Prime 5 := by decide
  haveI hf_splits : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨IsSplittingField.splits K f⟩
  haveI : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K f
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hf1.separable
  -- Cardinality of root set
  have h_card : Fintype.card (f.rootSet K) = 5 := by
    rw [Polynomial.card_rootSet_eq_natDegree hf1.separable hf_splits.out, hf2]
  -- Step 1: Find ϕ : K ≃ₐ[ℚ] K fixing a₁, a₂, a₃ with ϕ ≠ 1.
  set L : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({a₁, a₂, a₃} : Set K) with hL
  have h_a1L : a₁ ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  have h_a2L : a₂ ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  have h_a3L : a₃ ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  have h_fix_ne : L.fixingSubgroup ≠ ⊥ := by
    intro hbot
    apply h
    have h1 := IsGalois.fixedField_fixingSubgroup L
    rw [hbot] at h1
    have h2 : IntermediateField.fixedField (⊥ : Subgroup (K ≃ₐ[ℚ] K))
        = (⊤ : IntermediateField ℚ K) := by
      conv_lhs => rw [← IntermediateField.fixingSubgroup_top (F := ℚ) (E := K)]
      exact IsGalois.fixedField_fixingSubgroup _
    rw [h2] at h1
    exact h1.symm
  obtain ⟨ϕ, hϕ_mem, hϕ_ne⟩ : ∃ ϕ : K ≃ₐ[ℚ] K, ϕ ∈ L.fixingSubgroup ∧ ϕ ≠ 1 := by
    rcases Subgroup.bot_or_exists_ne_one L.fixingSubgroup with hbot | ⟨ϕ, hϕ, hϕ_ne⟩
    · exact (h_fix_ne hbot).elim
    · exact ⟨ϕ, hϕ, hϕ_ne⟩
  have h_ϕa1 : ϕ a₁ = a₁ := hϕ_mem ⟨a₁, h_a1L⟩
  have h_ϕa2 : ϕ a₂ = a₂ := hϕ_mem ⟨a₂, h_a2L⟩
  have h_ϕa3 : ϕ a₃ = a₃ := hϕ_mem ⟨a₃, h_a3L⟩
  -- Step 2: Lift ϕ to f.Gal via restrict, and to Perm via galActionHom.
  let σ : f.Gal := Polynomial.Gal.restrict f K ϕ
  let π : Equiv.Perm (f.rootSet K) := Polynomial.Gal.galActionHom f K σ
  have h_πa1 : π ⟨a₁, ha1₁⟩ = ⟨a₁, ha1₁⟩ :=
    Subtype.ext
      ((Polynomial.Gal.galActionHom_restrict (p := f) (E := K) ϕ ⟨a₁, ha1₁⟩).trans h_ϕa1)
  have h_πa2 : π ⟨a₂, ha1₂⟩ = ⟨a₂, ha1₂⟩ :=
    Subtype.ext
      ((Polynomial.Gal.galActionHom_restrict (p := f) (E := K) ϕ ⟨a₂, ha1₂⟩).trans h_ϕa2)
  have h_πa3 : π ⟨a₃, ha1₃⟩ = ⟨a₃, ha1₃⟩ :=
    Subtype.ext
      ((Polynomial.Gal.galActionHom_restrict (p := f) (E := K) ϕ ⟨a₃, ha1₃⟩).trans h_ϕa3)
  -- Step 3: π ≠ 1, because act = galActionHom ∘ restrict is injective on the action.
  have h_act_inj : ∀ {α β : K ≃ₐ[ℚ] K},
      Polynomial.Gal.galActionHom f K (Polynomial.Gal.restrict f K α)
        = Polynomial.Gal.galActionHom f K (Polynomial.Gal.restrict f K β) → α = β := by
    intro α β hαβ
    apply AlgEquiv.coe_algHom_injective
    refine AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet K f) ?_
    intro x hx
    have ha := Polynomial.Gal.galActionHom_restrict (p := f) (E := K) α ⟨x, hx⟩
    have hb := Polynomial.Gal.galActionHom_restrict (p := f) (E := K) β ⟨x, hx⟩
    rw [hαβ] at ha
    exact ha.symm.trans hb
  have h_π_ne : π ≠ 1 := by
    intro hπ1
    apply hϕ_ne
    apply h_act_inj
    show π = Polynomial.Gal.galActionHom f K (Polynomial.Gal.restrict f K 1)
    rw [hπ1, map_one, map_one]
  -- Step 4: π is a swap.
  -- The set of three distinct roots has cardinality 3.
  have h_card3 : ({⟨a₁, ha1₁⟩, ⟨a₂, ha1₂⟩, ⟨a₃, ha1₃⟩} : Finset (f.rootSet K)).card = 3 := by
    rw [show ({⟨a₁, ha1₁⟩, ⟨a₂, ha1₂⟩, ⟨a₃, ha1₃⟩} : Finset (f.rootSet K))
          = insert (⟨a₁, ha1₁⟩ : f.rootSet K)
              (insert (⟨a₂, ha1₂⟩ : f.rootSet K) {(⟨a₃, ha1₃⟩ : f.rootSet K)}) from rfl]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro hmem
      rw [Finset.mem_singleton] at hmem
      exact hne23 (Subtype.ext_iff.mp hmem)
    · intro hmem
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h12 | h13
      · exact hne12 (Subtype.ext_iff.mp h12)
      · exact hne31 (Subtype.ext_iff.mp h13).symm
  have h_supp_subset :
      π.support ⊆ Finset.univ \
        ({⟨a₁, ha1₁⟩, ⟨a₂, ha1₂⟩, ⟨a₃, ha1₃⟩} : Finset (f.rootSet K)) := by
    intro x hx
    rw [Equiv.Perm.mem_support] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hx h_πa1
    · exact hx h_πa2
    · exact hx h_πa3
  have h_supp_le : π.support.card ≤ 2 := by
    have h1 := Finset.card_le_card h_supp_subset
    have h2 :
        (Finset.univ \ ({⟨a₁, ha1₁⟩, ⟨a₂, ha1₂⟩, ⟨a₃, ha1₃⟩} : Finset (f.rootSet K))).card
          = 2 := by
      rw [Finset.card_sdiff_of_subset (by intro y _; exact Finset.mem_univ _)]
      rw [Finset.card_univ, h_card, h_card3]
    omega
  have h_supp_ge : 2 ≤ π.support.card := Equiv.Perm.two_le_card_support_of_ne_one h_π_ne
  have h_supp_eq : π.support.card = 2 := le_antisymm h_supp_le h_supp_ge
  have h_isSwap : π.IsSwap := Equiv.Perm.card_support_eq_two.mp h_supp_eq
  -- Step 5: Apply subgroup_eq_top_of_swap_mem to range of galActionHom.
  let H : Subgroup (Equiv.Perm (f.rootSet K)) := (Polynomial.Gal.galActionHom f K).range
  have h_π_mem : π ∈ H := ⟨σ, rfl⟩
  have hp5' : Nat.Prime (Fintype.card (f.rootSet K)) := h_card ▸ hp5
  have h_dvd_gal : 5 ∣ Nat.card f.Gal := by
    have hd : f.natDegree ∣ Nat.card f.Gal :=
      Polynomial.Gal.prime_degree_dvd_card hf1 (hf2 ▸ hp5)
    rwa [hf2] at hd
  -- |H| = |f.Gal| via `Nat.card`
  have h_card_H_nat : Nat.card H = Nat.card f.Gal := by
    refine (Nat.card_eq_of_bijective
      (f := fun g : f.Gal => (⟨Polynomial.Gal.galActionHom f K g, g, rfl⟩ : H)) ?_).symm
    refine ⟨?_, ?_⟩
    · intro a b hab
      exact Polynomial.Gal.galActionHom_injective f K (Subtype.ext_iff.mp hab)
    · rintro ⟨_, g, rfl⟩
      exact ⟨g, rfl⟩
  have h_card_nat : Nat.card (f.rootSet K) = 5 := by
    rw [Nat.card_eq_fintype_card]; exact h_card
  have h_H_top : H = ⊤ := by
    refine Equiv.Perm.subgroup_eq_top_of_swap_mem hp5' ?_ h_π_mem h_isSwap
    rw [Fintype.card_eq_nat_card (α := ↥H), h_card_H_nat,
      ← Nat.card_eq_fintype_card (α := f.rootSet K), h_card_nat]
    exact h_dvd_gal
  -- Step 6: galActionHom is bijective ⟹ MulEquiv f.Gal ≃* Perm (rootSet f K).
  have h_surj : Function.Surjective (Polynomial.Gal.galActionHom f K) := by
    intro y
    have : y ∈ H := h_H_top.symm ▸ Subgroup.mem_top y
    exact this
  let e1 : f.Gal ≃* Equiv.Perm (f.rootSet K) :=
    MulEquiv.ofBijective _ ⟨Polynomial.Gal.galActionHom_injective f K, h_surj⟩
  -- Step 7: Use card to get Perm (rootSet f K) ≃* Perm (Fin 5).
  let e0 : f.rootSet K ≃ Fin 5 := Fintype.equivFinOfCardEq h_card
  let e2 : Equiv.Perm (f.rootSet K) ≃* Equiv.Perm (Fin 5) := e0.permCongrHom
  exact ⟨e1.trans e2⟩
