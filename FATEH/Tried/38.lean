import Mathlib

open IntermediateField Module

/-- Helper: For a Galois extension `K/F` of degree `p^2` with Galois group
`G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)`, given a kernel `H` of a surjective
group hom `G →* Multiplicative (ZMod p)`, the fixed field `F₁ = fixedField H` is a cyclic
Galois extension of `F` of degree `p`, and there is `α ∈ K` with `α^p ∈ F` and `F⟮α⟯ = F₁`. -/
private lemma kummer_aux_exists_root {p : Nat} [Fact p.Prime]
    {F K : Type} [Field F] (hF : (primitiveRoots p F).Nonempty) [Field K] [Algebra F K]
    [IsGalois F K] [FiniteDimensional F K]
    (H : Subgroup (K ≃ₐ[F] K)) [hH : Subgroup.Normal H]
    (e : ((K ≃ₐ[F] K) ⧸ H) ≃* Multiplicative (ZMod p)) :
    ∃ (α : K), α ^ p ∈ (algebraMap F K).range ∧
      IntermediateField.adjoin F ({α} : Set K) = IntermediateField.fixedField H := by
  -- Cardinality computations.
  have hp_card : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_multiplicative, ZMod.card]
  have hQ_card : Nat.card ((K ≃ₐ[F] K) ⧸ H) = p := by
    rw [Nat.card_congr e.toEquiv]; exact hp_card
  -- The fixed field of H, with appropriate instances.
  set F₁ : IntermediateField F K := IntermediateField.fixedField H with hF₁
  -- IsGalois F F₁ via normality of H.
  have hG_F₁ : IsGalois F F₁ := IsGalois.of_fixedField_normal_subgroup H
  -- Cardinality of H equals p (Lagrange + |G/H|=p, |G|=p^2 implies |H|=p — but easier:
  -- use the iso `Gal(F₁/F) ≃ G/H` of cardinality p, and `[F₁:F] = |Gal(F₁/F)|`).
  have hAut_F₁ : Nat.card (F₁ ≃ₐ[F] F₁) = p := by
    have := IsGalois.normalAutEquivQuotient (L := K) (K := F) H
    rw [← Nat.card_congr this.toEquiv]
    exact hQ_card
  have hFinrank_F₁ : finrank F F₁ = p := by
    rw [← IsGalois.card_aut_eq_finrank F F₁]
    exact hAut_F₁
  -- F has primitive `finrank F F₁`-th roots = primitive p-th roots.
  have hPrim_F₁ : (primitiveRoots (finrank F F₁) F).Nonempty := by
    rw [hFinrank_F₁]; exact hF
  -- Gal(F₁/F) is cyclic since it has order p.
  have hCyc_F₁ : IsCyclic (F₁ ≃ₐ[F] F₁) := isCyclic_of_prime_card hAut_F₁
  -- Apply the cyclic Kummer lemma.
  obtain ⟨α', hα'_pow, hα'_top⟩ :=
    exists_root_adjoin_eq_top_of_isCyclic (K := F) (L := F₁) hPrim_F₁
  -- Lift α' from F₁ to K.
  refine ⟨F₁.val α', ?_, ?_⟩
  · -- α^p ∈ algebraMap F K's range.
    obtain ⟨a, ha⟩ := hα'_pow
    refine ⟨a, ?_⟩
    -- We have `α'^(finrank F F₁) = algebraMap F F₁ a` from `ha`, and finrank = p.
    -- Apply F₁.val to ha to get an equality in K.
    have ha' : (algebraMap F F₁) a = α' ^ p := by rw [ha, hFinrank_F₁]
    have step1 : F₁.val ((algebraMap F F₁) a) = F₁.val (α' ^ p) := by rw [ha']
    have step2 : F₁.val ((algebraMap F F₁) a) = (algebraMap F K) a := by
      simp
    have step3 : F₁.val (α' ^ p) = (F₁.val α') ^ p := map_pow _ _ _
    -- Combine: algebraMap F K a = (F₁.val α') ^ p.
    rw [step3] at step1
    rw [step2] at step1
    exact step1
  · -- F⟮α⟯ = F₁ via lift.
    have h_lift : IntermediateField.lift (F⟮α'⟯) = IntermediateField.adjoin F ({F₁.val α'} : Set K) := by
      rw [IntermediateField.lift_adjoin_simple]
      rfl
    rw [← h_lift, hα'_top, IntermediateField.lift_top]

open IntermediateField Module

/--
Let $p$ be a prime number and let $F$ be a field containing $p$-th roots of unity.
Let $K$ be a Galois extension of $F$ with Galois group $\mathbb{Z}_p \times \mathbb{Z}_p$.
Show that there exist two elements $\alpha, \beta \in K^\times$ such that
$K= F(\alpha, \beta)$ and $a = \alpha^p, b = \beta^p \in F$.
-/
theorem exists_pow_p_mem_algebraMap_and_adjoin_eq_top {p : Nat} [Fact p.Prime]
    {F K : Type} [Field F] (hF : (primitiveRoots p F).Nonempty) [Field K] [Algebra F K]
    [IsGalois F K] (hK : (K ≃ₐ[F] K) ≃* Multiplicative (ZMod p × ZMod p)) :
    ∃ (α β : K), α ≠ 0 ∧ β ≠ 0 ∧ α ^ p ∈ (algebraMap F K).range ∧ β ^ p ∈ (algebraMap F K).range ∧
    IntermediateField.adjoin F {α, β} = ⊤ := by
  -- Step 1: Compose hK with `prodMultiplicative` to get a clean splitting.
  set e : (K ≃ₐ[F] K) ≃* (Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
    hK.trans (MulEquiv.prodMultiplicative (ZMod p) (ZMod p)) with he
  -- Step 2: Cardinality of the Galois group is p^2; hence K/F is finite-dimensional.
  have hG_card : Nat.card (K ≃ₐ[F] K) = p * p := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod]
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_multiplicative, ZMod.card]
  haveI : Finite (K ≃ₐ[F] K) := Nat.finite_of_card_ne_zero (by
    rw [hG_card]; exact mul_ne_zero (Fact.out (p := p.Prime)).ne_zero (Fact.out (p := p.Prime)).ne_zero)
  haveI : FiniteDimensional F K := IsGalois.finiteDimensional_of_finite F K
  -- Step 3: Define the two projection homomorphisms and their kernels.
  let φ₁ : (K ≃ₐ[F] K) →* Multiplicative (ZMod p) :=
    (MonoidHom.fst (Multiplicative (ZMod p)) (Multiplicative (ZMod p))).comp e.toMonoidHom
  let φ₂ : (K ≃ₐ[F] K) →* Multiplicative (ZMod p) :=
    (MonoidHom.snd (Multiplicative (ZMod p)) (Multiplicative (ZMod p))).comp e.toMonoidHom
  let H₁ : Subgroup (K ≃ₐ[F] K) := φ₁.ker
  let H₂ : Subgroup (K ≃ₐ[F] K) := φ₂.ker
  haveI hH₁_normal : Subgroup.Normal H₁ := φ₁.normal_ker
  haveI hH₂_normal : Subgroup.Normal H₂ := φ₂.normal_ker
  -- Step 4: φ₁ and φ₂ are surjective.
  have hφ₁_surj : Function.Surjective φ₁ := by
    intro y
    obtain ⟨g, hg⟩ := e.surjective (y, 1)
    exact ⟨g, by simp [φ₁, hg]⟩
  have hφ₂_surj : Function.Surjective φ₂ := by
    intro y
    obtain ⟨g, hg⟩ := e.surjective (1, y)
    exact ⟨g, by simp [φ₂, hg]⟩
  -- Step 5: Get the iso G/H_i ≃ Multiplicative (ZMod p).
  let e₁ : (K ≃ₐ[F] K) ⧸ H₁ ≃* Multiplicative (ZMod p) :=
    QuotientGroup.quotientKerEquivOfSurjective φ₁ hφ₁_surj
  let e₂ : (K ≃ₐ[F] K) ⧸ H₂ ≃* Multiplicative (ZMod p) :=
    QuotientGroup.quotientKerEquivOfSurjective φ₂ hφ₂_surj
  -- Step 6: Apply the auxiliary lemma to get α and β.
  obtain ⟨α, hα_pow, hα_adj⟩ := kummer_aux_exists_root hF H₁ e₁
  obtain ⟨β, hβ_pow, hβ_adj⟩ := kummer_aux_exists_root hF H₂ e₂
  -- Step 7: Show α ≠ 0 and β ≠ 0 using [F₁ : F] = p > 1.
  have hp1 : 1 < p := (Fact.out (p := p.Prime)).one_lt
  have hα_ne_zero : α ≠ 0 := by
    intro h
    rw [h, IntermediateField.adjoin_zero] at hα_adj
    -- hα_adj : ⊥ = fixedField H₁
    have hbot : finrank F (IntermediateField.fixedField H₁) = 1 := by
      rw [← hα_adj]; exact IntermediateField.finrank_bot
    -- But we computed it to be p, contradiction.
    have hAut_F₁ : Nat.card (IntermediateField.fixedField H₁ ≃ₐ[F]
        IntermediateField.fixedField H₁) = p := by
      have iso := IsGalois.normalAutEquivQuotient (L := K) (K := F) H₁
      rw [← Nat.card_congr iso.toEquiv]
      rw [Nat.card_congr e₁.toEquiv]
      rw [Nat.card_eq_fintype_card]
      simp [Fintype.card_multiplicative, ZMod.card]
    haveI hG_F₁ : IsGalois F (IntermediateField.fixedField H₁) :=
      IsGalois.of_fixedField_normal_subgroup H₁
    have hFin : finrank F (IntermediateField.fixedField H₁) = p := by
      rw [← IsGalois.card_aut_eq_finrank F (IntermediateField.fixedField H₁)]
      exact hAut_F₁
    rw [hFin] at hbot
    omega
  have hβ_ne_zero : β ≠ 0 := by
    intro h
    rw [h, IntermediateField.adjoin_zero] at hβ_adj
    have hbot : finrank F (IntermediateField.fixedField H₂) = 1 := by
      rw [← hβ_adj]; exact IntermediateField.finrank_bot
    have hAut_F₂ : Nat.card (IntermediateField.fixedField H₂ ≃ₐ[F]
        IntermediateField.fixedField H₂) = p := by
      have iso := IsGalois.normalAutEquivQuotient (L := K) (K := F) H₂
      rw [← Nat.card_congr iso.toEquiv]
      rw [Nat.card_congr e₂.toEquiv]
      rw [Nat.card_eq_fintype_card]
      simp [Fintype.card_multiplicative, ZMod.card]
    haveI hG_F₂ : IsGalois F (IntermediateField.fixedField H₂) :=
      IsGalois.of_fixedField_normal_subgroup H₂
    have hFin : finrank F (IntermediateField.fixedField H₂) = p := by
      rw [← IsGalois.card_aut_eq_finrank F (IntermediateField.fixedField H₂)]
      exact hAut_F₂
    rw [hFin] at hbot
    omega
  -- Step 8: Show H₁ ⊓ H₂ = ⊥.
  have hH₁H₂_inf : H₁ ⊓ H₂ = ⊥ := by
    ext g
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    constructor
    · rintro ⟨h1, h2⟩
      -- h1 : φ₁ g = 1, h2 : φ₂ g = 1, so e g = (1, 1) = 1, hence g = 1.
      have he_one : e g = 1 := by
        have h1' : (e g).1 = 1 := h1
        have h2' : (e g).2 = 1 := h2
        ext
        · exact h1'
        · exact h2'
      have : g = e.symm 1 := by
        rw [← he_one]; exact (e.symm_apply_apply g).symm
      rw [this, map_one]
    · intro h; subst h
      exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩
  -- Step 9: Show F⟮α, β⟯ = ⊤ via Galois correspondence.
  refine ⟨α, β, hα_ne_zero, hβ_ne_zero, hα_pow, hβ_pow, ?_⟩
  have h_pair : IntermediateField.adjoin F ({α, β} : Set K)
      = IntermediateField.adjoin F ({α} : Set K) ⊔ IntermediateField.adjoin F ({β} : Set K) := by
    rw [← IntermediateField.adjoin_union]
    rfl
  rw [h_pair, hα_adj, hβ_adj]
  -- Now goal: fixedField H₁ ⊔ fixedField H₂ = ⊤.
  -- Strategy: show its fixingSubgroup equals ⊥, then use fixedField_fixingSubgroup.
  have hfix : (IntermediateField.fixedField H₁ ⊔ IntermediateField.fixedField H₂
      : IntermediateField F K).fixingSubgroup = ⊥ := by
    rw [IntermediateField.fixingSubgroup_sup,
        IntermediateField.fixingSubgroup_fixedField,
        IntermediateField.fixingSubgroup_fixedField]
    exact hH₁H₂_inf
  -- Now apply fixedField_fixingSubgroup to recover the IntermediateField.
  rw [← IsGalois.fixedField_fixingSubgroup
      (IntermediateField.fixedField H₁ ⊔ IntermediateField.fixedField H₂), hfix]
  exact IntermediateField.fixedField_bot
