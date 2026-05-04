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
  have hp_deg : p.natDegree = 2 := by simp [hp_def, natDegree_X_pow_sub_C]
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
  · -- Reverse direction
    sorry
