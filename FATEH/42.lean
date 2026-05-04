import Mathlib

open IntermediateField AdjoinRoot Polynomial

/--
Let \( K \) be a field with \( \operatorname{char}(K) \neq 2 \). Consider Galois extensions
\( L/K \) with \( \operatorname{Gal}(L/K) \cong (\mathbb{Z}/2\mathbb{Z})^2 \). Let \( c \in L^\times
\) be a nonsquare, and let \( E = K(\sqrt{c}) \). Prove that \( E \) is Galois over \( K \) if and
only if for each \( \sigma \in \operatorname{Gal}(L/K) \), the ratio \( \sigma(c)/c \) is a square
in \( L \).
-/
theorem isGalois_adjoin_iff_isSquare (K L : Type) [Field K] [Field L] (h : ¬ CharP K 2) [Algebra K L] [IsGalois K L]
    (f : (L ≃ₐ[K] L) ≃* Multiplicative (ZMod 2 × ZMod 2)) (c : Lˣ) (hc : c.1 ≠ 0)
    (hcs : ¬ IsSquare c.1) [Fact (Irreducible (X ^ 2 - C c.1))] :
    IsGalois K (AdjoinRoot (X ^ 2 - C c.1)) ↔ ∀ σ : (L ≃ₐ[K] L), IsSquare (σ c / c) := by
  set p : L[X] := X^2 - C c.1 with hp_def
  set E := AdjoinRoot p with hE_def
  set α : E := AdjoinRoot.root p with hα_def
  -- Basic facts about p
  have hp_irr : Irreducible p := Fact.out
  have hp_ne : p ≠ 0 := hp_irr.ne_zero
  have hp_deg : p.natDegree = 2 := by simp [hp_def]
  -- α^2 = c (in E)
  have hα_sq : α ^ 2 = (algebraMap L E) c.1 := by
    have h1 := AdjoinRoot.eval₂_root p
    simp [hp_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h1
    rw [sub_eq_zero] at h1
    exact h1
  -- Gal(L/K) is finite, hence L/K is finite-dim
  haveI hGal_fin : Finite (L ≃ₐ[K] L) := Finite.of_equiv _ f.toEquiv.symm
  haveI : FiniteDimensional K L := IsGalois.finiteDimensional_of_finite K L
  -- E/L is finite-dim of degree 2
  haveI : FiniteDimensional L E := (AdjoinRoot.powerBasis hp_ne).finite
  haveI : FiniteDimensional K E := Module.Finite.trans L E
  -- Char ≠ 2 in L
  have h2L : (2 : L) ≠ 0 := by
    intro h2L
    apply h
    have h2K : (2 : K) = 0 := by
      have inj := FaithfulSMul.algebraMap_injective K L
      apply inj
      rw [map_ofNat, map_zero]
      exact h2L
    rw [show (2 : K) = ((2 : ℕ) : K) by norm_num] at h2K
    exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2K
  -- p is monic
  have hp_monic : p.Monic := by simp [hp_def, monic_X_pow_sub_C _ (by norm_num : (2 : ℕ) ≠ 0)]
  have hp_degW : p.degree = 2 := by simp [hp_def, degree_X_pow_sub_C]
  -- σ ↑c / ↑c viewed as L-element equals σ c.1 / c.1
  -- Key decomposition: every x ∈ E has x = u + v · α for some u, v ∈ L
  have decomp : ∀ x : E, ∃ u v : L,
      x = (algebraMap L E) u + (algebraMap L E) v * α := by
    intro x
    obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (g := p) x
    set r := g %ₘ p with hr_def
    have hr_deg : r.degree < p.degree := degree_modByMonic_lt g hp_monic
    have hr_le : r.natDegree ≤ 1 := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · simp [hr0]
      · have := (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr (by rw [hp_degW] at hr_deg; exact_mod_cast hr_deg : r.degree < (2 : ℕ))
        omega
    obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hr_le
    refine ⟨b, a, ?_⟩
    have hg_eq : x = AdjoinRoot.mk p r := by
      rw [hr_def]
      have := Polynomial.modByMonic_eq_sub_mul_div g hp_monic
      rw [← hg]
      rw [show g %ₘ p = g - p * (g /ₘ p) from this]
      rw [map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero]
    rw [hg_eq, hab]
    rw [map_add, map_mul]
    show (AdjoinRoot.mk p) (C a) * (AdjoinRoot.mk p) X + (AdjoinRoot.mk p) (C b)
       = (algebraMap L E) b + (algebraMap L E) a * α
    have hC : ∀ y : L, (AdjoinRoot.mk p) (C y) = (algebraMap L E) y := fun y => rfl
    have hX : (AdjoinRoot.mk p) X = α := rfl
    rw [hC, hC, hX]
    ring
  -- Uniqueness of decomposition (uses hcs)
  have uniq : ∀ u v : L, (algebraMap L E) u + (algebraMap L E) v * α = 0 → u = 0 ∧ v = 0 := by
    intros u v huv
    by_cases hv : v = 0
    · subst hv
      rw [map_zero, zero_mul, add_zero] at huv
      exact ⟨(FaithfulSMul.algebraMap_injective L E) (by rw [huv]; simp), rfl⟩
    · exfalso
      apply hcs
      have hv' : (algebraMap L E) v ≠ 0 := fun h =>
        hv ((FaithfulSMul.algebraMap_injective L E) (by rw [h]; simp))
      have hα_eq : α = (algebraMap L E) (-u / v) := by
        rw [show (algebraMap L E) (-u / v) = -(algebraMap L E) u / (algebraMap L E) v by
          rw [map_div₀, map_neg]]
        rw [eq_div_iff hv']
        linear_combination huv
      have : (algebraMap L E) ((-u / v)^2) = (algebraMap L E) c.1 := by
        rw [map_pow, ← hα_eq, hα_sq]
      refine ⟨-u/v, ?_⟩
      have h2 : (-u/v)^2 = c.1 := (FaithfulSMul.algebraMap_injective L E) this
      rw [show (-u/v) * (-u/v) = (-u/v)^2 from (sq (-u/v)).symm]
      exact h2.symm
  -- Strengthened uniqueness
  have uniq' : ∀ u₁ v₁ u₂ v₂ : L,
      (algebraMap L E) u₁ + (algebraMap L E) v₁ * α
        = (algebraMap L E) u₂ + (algebraMap L E) v₂ * α
      → u₁ = u₂ ∧ v₁ = v₂ := by
    intros u₁ v₁ u₂ v₂ heq
    have : (algebraMap L E) (u₁ - u₂) + (algebraMap L E) (v₁ - v₂) * α = 0 := by
      rw [map_sub, map_sub]
      linear_combination heq
    obtain ⟨h1, h2⟩ := uniq _ _ this
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  -- σ * σ = 1 for all σ in Gal(L/K) (using (Z/2)² structure)
  have hσ_sq_mul : ∀ σ : (L ≃ₐ[K] L), σ * σ = 1 := by
    intro σ
    apply f.injective
    rw [map_mul, map_one]
    have hsq : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x * x = 1 := by
      intro x
      rcases x with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> rfl
    exact hsq (f σ)
  have hσ_sq : ∀ σ : (L ≃ₐ[K] L), ∀ x : L, σ (σ x) = x := by
    intro σ x
    have h1 : (σ * σ) x = (1 : (L ≃ₐ[K] L)) x := by rw [hσ_sq_mul σ]
    simpa using h1
  -- Forward and reverse directions
  refine ⟨fun hGalE σ => ?_, fun hsq => ?_⟩
  · -- Forward direction
    haveI : Normal K E := IsGalois.to_normal
    -- Lift σ to τ : E ≃ₐ[K] E
    let τ : E ≃ₐ[K] E := σ.liftNormal E
    have hτc : τ ((algebraMap L E) c.1) = (algebraMap L E) (σ c.1) :=
      AlgEquiv.liftNormal_commutes σ E c.1
    -- (τ α)² = (algebraMap L E) (σ c.1)
    have hτα_sq : τ α ^ 2 = (algebraMap L E) (σ c.1) := by
      rw [← map_pow, hα_sq, hτc]
    -- Decompose τ α
    obtain ⟨u, v, hτα⟩ := decomp (τ α)
    -- Square the decomposition
    have hτα_sq' : ((algebraMap L E) u + (algebraMap L E) v * α) ^ 2 =
        (algebraMap L E) (u^2 + v^2 * c.1) + (algebraMap L E) (2 * u * v) * α := by
      have hh : ((algebraMap L E) u + (algebraMap L E) v * α) ^ 2 =
          (algebraMap L E) u ^ 2 + (algebraMap L E) v ^ 2 * α^2
          + 2 * (algebraMap L E) u * (algebraMap L E) v * α := by ring
      rw [hh, hα_sq]
      simp only [map_add, map_mul, map_pow, map_ofNat]
    -- Combine: (alg)(u² + v²c) + (alg)(2uv) * α = (alg)(σ c)
    have heq : (algebraMap L E) (u^2 + v^2 * c.1) + (algebraMap L E) (2 * u * v) * α
              = (algebraMap L E) (σ c.1) + (algebraMap L E) 0 * α := by
      rw [← hτα_sq', ← hτα, hτα_sq]
      simp
    obtain ⟨h_real, h_imag⟩ := uniq' _ _ _ _ heq
    -- 2uv = 0 → u = 0 or v = 0
    have huv : u = 0 ∨ v = 0 := by
      have huv0 : u * v = 0 := by
        have h2 : (2 : L) * (u * v) = 0 := by linear_combination h_imag
        rcases mul_eq_zero.mp h2 with h2eq | huv
        · exact absurd h2eq h2L
        · exact huv
      exact mul_eq_zero.mp huv0
    -- Case analysis
    rcases huv with hu | hv
    · -- u = 0: σ c.1 = v² c.1, so σc/c = v² is a square
      subst hu
      simp at h_real
      -- h_real : v ^ 2 * c.1 = σ c.1
      refine ⟨v, ?_⟩
      rw [show (v * v : L) = v ^ 2 by ring, ← h_real]
      field_simp
    · -- v = 0: σ c.1 = u² is a square, contradicts hcs via σ² = 1
      subst hv
      simp at h_real
      exfalso
      apply hcs
      refine ⟨σ u, ?_⟩
      have hcc : c.1 = (σ u) * (σ u) := by
        have hh : σ (σ c.1) = σ (u^2) := congrArg σ h_real.symm
        rw [hσ_sq σ c.1, map_pow, sq] at hh
        exact hh
      exact hcc
  · -- Reverse direction: count automorphisms
    -- For each σ, choose w_σ with σ(c.1) = w_σ² · c.1
    have hw_exists : ∀ σ : (L ≃ₐ[K] L), ∃ w : L, σ c.1 = w^2 * c.1 := by
      intro σ
      obtain ⟨r, hr⟩ := hsq σ
      refine ⟨r, ?_⟩
      have hcL : (c : L) ≠ 0 := c.ne_zero
      field_simp at hr
      linear_combination hr
    classical
    let w : (L ≃ₐ[K] L) → L := fun σ => (hw_exists σ).choose
    have hw : ∀ σ, σ c.1 = (w σ)^2 * c.1 := fun σ => (hw_exists σ).choose_spec
    -- w σ ≠ 0
    have hw_ne : ∀ σ : (L ≃ₐ[K] L), w σ ≠ 0 := by
      intro σ hwσ
      have hzσ : σ c.1 = 0 := by rw [hw σ, hwσ]; ring
      have hzc : c.1 = 0 := σ.injective (by rw [hzσ, map_zero])
      exact hc hzc
    -- Helper: construct AlgHom for each (σ, ε)
    have mkφ : ∀ (σ : L ≃ₐ[K] L) (b : Bool), ∃ φ : E →ₐ[K] E,
        (∀ y : L, φ ((algebraMap L E) y) = (algebraMap L E) (σ y)) ∧
        (φ α = (if b then (1 : L) else -1) • ((algebraMap L E) (w σ) * α)) := by
      intro σ b
      set i : L →ₐ[K] E := (IsScalarTower.toAlgHom K L E).comp σ.toAlgHom with hi_def
      set xx : E := (if b then (1 : L) else -1) • ((algebraMap L E) (w σ) * α) with hxx_def
      have hxx_sq : xx^2 = (algebraMap L E) (σ c.1) := by
        have hsgn : ((if b then (1 : L) else -1) : L) ^ 2 = 1 := by cases b <;> simp
        rw [hxx_def, Algebra.smul_def, mul_pow, mul_pow, ← map_pow, hsgn, map_one,
            one_mul, ← map_pow, hα_sq, hw σ, map_mul, map_pow]
      have heval : eval₂ (i : L →+* E) xx p = 0 := by
        show eval₂ (i : L →+* E) xx (X^2 - C c.1) = 0
        simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
        rw [sub_eq_zero]
        change xx^2 = i c.1
        rw [hxx_sq]
        rfl
      refine ⟨AdjoinRoot.liftAlgHom p i xx heval, ?_, ?_⟩
      · intro y
        show (AdjoinRoot.liftAlgHom p i xx heval) ((AdjoinRoot.of p) y) = (algebraMap L E) (σ y)
        exact AdjoinRoot.lift_of heval
      · show (AdjoinRoot.liftAlgHom p i xx heval) (AdjoinRoot.root p) = xx
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
    -- For each (σ, b), pick the AlgHom (and upgrade to AlgEquiv)
    let ψ : (L ≃ₐ[K] L) × Bool → (E ≃ₐ[K] E) := fun pr =>
      AlgEquiv.ofBijective (mkφ pr.1 pr.2).choose (AlgHom.bijective _)
    have hψ_L : ∀ (σ : (L ≃ₐ[K] L)) (b : Bool) (y : L),
        ψ ⟨σ, b⟩ ((algebraMap L E) y) = (algebraMap L E) (σ y) :=
      fun σ b y => (mkφ σ b).choose_spec.1 y
    have hψ_α : ∀ (σ : (L ≃ₐ[K] L)) (b : Bool),
        ψ ⟨σ, b⟩ α = (if b then (1 : L) else -1) • ((algebraMap L E) (w σ) * α) :=
      fun σ b => (mkφ σ b).choose_spec.2
    -- ψ is injective
    have hα_ne : α ≠ 0 := by
      intro hα0
      have h0 : α^2 = 0 := by rw [hα0]; ring
      rw [hα_sq] at h0
      exact hc ((FaithfulSMul.algebraMap_injective L E) (by rw [h0]; simp))
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨σ₁, b₁⟩ ⟨σ₂, b₂⟩ heq
      have heq_app : ∀ x : E, ψ ⟨σ₁, b₁⟩ x = ψ ⟨σ₂, b₂⟩ x := fun x => by rw [heq]
      -- σ₁ = σ₂
      have hσ_eq : σ₁ = σ₂ := by
        ext y
        have hh := heq_app ((algebraMap L E) y)
        rw [hψ_L, hψ_L] at hh
        exact (FaithfulSMul.algebraMap_injective L E) hh
      subst hσ_eq
      -- b₁ = b₂
      have hb_eq : b₁ = b₂ := by
        have hh := heq_app α
        rw [hψ_α, hψ_α] at hh
        rw [Algebra.smul_def, Algebra.smul_def] at hh
        have hwL_ne : (algebraMap L E) (w σ₁) ≠ 0 := fun he =>
          hw_ne σ₁ ((FaithfulSMul.algebraMap_injective L E) (by rw [he]; simp))
        have h_mul_ne : (algebraMap L E) (w σ₁) * α ≠ 0 := mul_ne_zero hwL_ne hα_ne
        have hε_eq : (algebraMap L E) ((if b₁ then (1 : L) else -1)) =
                     (algebraMap L E) ((if b₂ then (1 : L) else -1)) :=
          mul_right_cancel₀ h_mul_ne hh
        have hbb : (if b₁ then (1 : L) else -1) = (if b₂ then (1 : L) else -1) :=
          (FaithfulSMul.algebraMap_injective L E) hε_eq
        have h1ne : (1 : L) ≠ -1 := by
          intro he
          apply h2L
          linear_combination he
        rcases b₁ with _ | _ <;> rcases b₂ with _ | _
        · rfl
        · simp at hbb; exact absurd hbb.symm h1ne
        · simp at hbb; exact absurd hbb h1ne
        · rfl
      subst hb_eq
      rfl
    -- Cardinality argument
    have hL_card : Nat.card (L ≃ₐ[K] L) = 4 := by
      have hh : Nat.card (L ≃ₐ[K] L) = Nat.card (Multiplicative (ZMod 2 × ZMod 2)) :=
        Nat.card_congr f.toEquiv
      rw [hh, Nat.card_eq_fintype_card]
      simp
    have hBool_card : Nat.card Bool = 2 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have card_prod : Nat.card ((L ≃ₐ[K] L) × Bool) = 8 := by
      rw [Nat.card_prod, hL_card, hBool_card]
    -- |Gal(E/K)| ≥ 8
    have card_E_ge : 8 ≤ Nat.card (E ≃ₐ[K] E) := by
      rw [← card_prod]
      exact Nat.card_le_card_of_injective ψ hψ_inj
    -- finrank K E = 8
    have hrank : Module.finrank K E = 8 := by
      rw [show (8 : ℕ) = 4 * 2 from rfl]
      rw [← Module.finrank_mul_finrank K L E]
      have hL_rank : Module.finrank K L = 4 := by
        have := IsGalois.card_aut_eq_finrank K L
        have hL : Nat.card (L ≃ₐ[K] L) = 4 := by
          have : Nat.card (L ≃ₐ[K] L) = Nat.card (Multiplicative (ZMod 2 × ZMod 2)) :=
            Nat.card_congr f.toEquiv
          simpa using this
        omega
      have hE_rank : Module.finrank L E = 2 := by
        rw [PowerBasis.finrank (AdjoinRoot.powerBasis hp_ne)]
        show p.natDegree = 2
        exact hp_deg
      rw [hL_rank, hE_rank]
    -- |Gal(E/K)| ≤ finrank K E (via Nat.card to AlgHom)
    have card_E_le' : Nat.card (E ≃ₐ[K] E) ≤ Module.finrank K E := by
      have h1 : Nat.card (E ≃ₐ[K] E) ≤ Nat.card (E →ₐ[K] E) :=
        Nat.card_le_card_of_injective AlgEquiv.toAlgHom
          (fun x y hxy => by ext z; exact AlgHom.congr_fun hxy z)
      have h2 : Nat.card (E →ₐ[K] E) ≤ Module.finrank K E := card_algHom_le_finrank K E E
      omega
    -- Conclude
    apply IsGalois.of_card_aut_eq_finrank
    show Nat.card (E ≃ₐ[K] E) = Module.finrank K E
    -- We have: 8 ≤ card ≤ finrank K E = 8
    have hr : Module.finrank K E = 8 := hrank
    omega
