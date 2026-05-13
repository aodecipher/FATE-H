import Mathlib

open IntermediateField

/-- Lüroth-style helper: if `K = F⟮θ⟯` and `L` is a non-trivial intermediate field, then
`θ` is integral over `L`. -/
private lemma luroth_isIntegral {F K : Type} [Field F] [Field K] [Algebra F K]
    {θ : K} (h : F⟮θ⟯ = ⊤) (L : IntermediateField F K) (hL : L ≠ ⊥) :
    IsIntegral (↥L) θ := by
  -- Pick α ∈ L with α ∉ ⊥
  obtain ⟨α, hαL, hαbot⟩ : ∃ α : K, α ∈ L ∧ α ∉ (⊥ : IntermediateField F K) := by
    by_contra hcontra
    push_neg at hcontra
    exact hL (le_antisymm (fun x hx ↦ hcontra x hx) bot_le)
  -- Express α via θ using simple adjoin description
  have hαK : α ∈ (⊤ : IntermediateField F K) := IntermediateField.mem_top
  rw [← h, IntermediateField.mem_adjoin_simple_iff] at hαK
  obtain ⟨r, s, hαeq⟩ := hαK
  -- aeval θ s ≠ 0; otherwise α = 0 ∈ ⊥
  have hs_ne : (Polynomial.aeval θ) s ≠ 0 := by
    intro hs_zero
    apply hαbot
    rw [hαeq, hs_zero, div_zero]
    exact zero_mem _
  -- Multiply through to clear the division
  have h_α_eval : α * (Polynomial.aeval θ) s = (Polynomial.aeval θ) r := by
    rw [hαeq]
    field_simp
  -- Construct polynomial p over L: p = C α' * sL - rL where α' = α (as elt of L)
  let α' : ↥L := ⟨α, hαL⟩
  let p : Polynomial (↥L) :=
    Polynomial.C α' * s.map (algebraMap F (↥L)) - r.map (algebraMap F (↥L))
  -- aeval θ p = 0
  have hp_eval : (Polynomial.aeval θ) p = 0 := by
    simp only [p, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap]
    show ((algebraMap (↥L) K) α') * (Polynomial.aeval θ) s - (Polynomial.aeval θ) r = 0
    have : (algebraMap (↥L) K) α' = α := rfl
    rw [this, h_α_eval, sub_self]
  -- p ≠ 0 (otherwise α ∈ ⊥, contradiction)
  have hp_ne : p ≠ 0 := by
    intro hp_zero
    have heq : Polynomial.C α' * s.map (algebraMap F (↥L)) = r.map (algebraMap F (↥L)) := by
      have := hp_zero
      simp only [p, sub_eq_zero] at this
      exact this
    -- s ≠ 0 since aeval θ s ≠ 0
    have hs_nz : s ≠ 0 := fun hs0 ↦ hs_ne (by rw [hs0, map_zero])
    -- Pick a nonzero coefficient of s
    obtain ⟨n, hn⟩ : ∃ n, s.coeff n ≠ 0 := by
      by_contra hnone
      push_neg at hnone
      exact hs_nz (Polynomial.ext (fun n ↦ by simp [hnone n]))
    -- Compare coefficients at n: α' * (s.coeff n) = (r.coeff n) (in L)
    have hcoeff : α' * (algebraMap F (↥L)) (s.coeff n) = (algebraMap F (↥L)) (r.coeff n) := by
      have hh := congrArg (fun q => Polynomial.coeff q n) heq
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map] at hh
      exact hh
    have hsn_ne : (algebraMap F (↥L)) (s.coeff n) ≠ 0 := (map_ne_zero _).mpr hn
    -- So α' = algebraMap F L (r.coeff n / s.coeff n), hence α ∈ ⊥
    have hα'_eq : α' = (algebraMap F (↥L)) (r.coeff n / s.coeff n) := by
      rw [map_div₀]
      field_simp
      linear_combination hcoeff
    apply hαbot
    rw [IntermediateField.mem_bot]
    refine ⟨r.coeff n / s.coeff n, ?_⟩
    show (algebraMap F K) (r.coeff n / s.coeff n) = α
    have : α = (algebraMap (↥L) K) α' := rfl
    rw [this, hα'_eq]
    rfl
  -- θ is algebraic over L → integral (since L is a field)
  exact IsAlgebraic.isIntegral ⟨p, hp_ne, hp_eval⟩

/--
Let $K/F$ be a simple algebraic extension. Let $K = F(\theta)$. Let $L$ be an intermediate field
of $K/F$. Show that the minimal polynomial of $\theta$ over $L$: $g(x) = x^r+\alpha_1x^{r-1} +
\cdots +\alpha_r$, satisfies that $F(\alpha_1, \dots, \alpha_r) = L$.
-/
theorem adjoin_minpoly_coeffs_toSet_eq {F K : Type} [Field F] [Field K]
    [Algebra F K] {θ : K} (L : IntermediateField F K) (h : F⟮θ⟯ = ⊤) :
    IntermediateField.adjoin F ((↑)'' (minpoly L θ).coeffs.toSet : Set K) = L := by
  -- Easy direction: the adjoined set is contained in L
  have hsub : IntermediateField.adjoin F
      (((↑) : (↥L) → K) '' (minpoly (↥L) θ).coeffs.toSet) ≤ L := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro x ⟨a, _, rfl⟩
    exact a.2
  -- Case split on whether L = ⊥
  by_cases hLbot : L = ⊥
  · -- L = ⊥ case: both sides are ⊥
    exact le_antisymm hsub (hLbot ▸ bot_le)
  · -- L ≠ ⊥ case: use the Lüroth helper to get IsIntegral L θ, then finrank argument
    have hθ : IsIntegral (↥L) θ := luroth_isIntegral h L hLbot
    -- Set up notations
    set S : Set K := ((↑) : (↥L) → K) '' (minpoly (↥L) θ).coeffs.toSet with hS_def
    set L' : IntermediateField F K := IntermediateField.adjoin F S with hL'_def
    -- Show K = L⟮θ⟯ as IntermediateField over L
    have hLθ_top : (IntermediateField.adjoin (↥L) {θ} : IntermediateField (↥L) K) = ⊤ :=
      IntermediateField.adjoin_eq_top_of_adjoin_eq_top F h
    -- FiniteDimensional L K
    haveI hLfin : FiniteDimensional (↥L) K := by
      have hf : FiniteDimensional (↥L) (↥(IntermediateField.adjoin (↥L) {θ})) :=
        IntermediateField.adjoin.finiteDimensional hθ
      rw [hLθ_top] at hf
      exact (IntermediateField.topEquiv (F := (↥L)) (E := K)).toLinearEquiv.finiteDimensional
    -- The mapped polynomial g and its coefficients
    set g : Polynomial K := (minpoly (↥L) θ).map (algebraMap (↥L) K) with hg_def
    -- Show ↑g.coeffs = S as sets
    have hcoeffs_eq : (↑g.coeffs : Set K) = S := by
      ext x
      simp only [hS_def, Finset.mem_coe, Set.mem_image, Polynomial.mem_coeffs_iff,
                 hg_def, Polynomial.coeff_map]
      constructor
      · rintro ⟨n, hn, rfl⟩
        refine ⟨(minpoly (↥L) θ).coeff n, ⟨n, ?_, rfl⟩, rfl⟩
        rw [Polynomial.mem_support_iff] at hn ⊢
        contrapose! hn
        rw [Polynomial.coeff_map, hn, map_zero]
      · rintro ⟨a, ⟨n, hn, rfl⟩, rfl⟩
        refine ⟨n, ?_, rfl⟩
        rw [Polynomial.mem_support_iff] at hn ⊢
        rw [Polynomial.coeff_map]
        exact fun heq ↦ hn ((algebraMap (↥L) K).injective (heq.trans (map_zero _).symm))
    -- The coeffs of g are in L', which gives us a polynomial in L'[X]
    have hg_in_L' : (↑g.coeffs : Set K) ⊆ (L' : Set K) := by
      rw [hcoeffs_eq, hL'_def]
      exact IntermediateField.subset_adjoin F S
    -- θ is integral over L' (the polynomial g restricted to L' annihilates θ)
    have hθL' : IsIntegral (↥L') θ := by
      refine ⟨g.toSubring L'.toSubring hg_in_L', ?_, ?_⟩
      · -- monic
        have hmon : g.Monic := (minpoly.monic hθ).map _
        exact (Polynomial.monic_toSubring _ _ _).mpr hmon
      · -- eval₂ (algebraMap (↥L') K) θ = 0
        rw [Polynomial.eval₂_eq_eval_map]
        erw [g.map_toSubring L'.toSubring]
        rw [Polynomial.eval_map_algebraMap]
        exact minpoly.aeval (↥L) θ
    -- L' ≤ L (from hsub, after rewriting)
    have hL'_le : L' ≤ L := by
      rw [hL'_def]
      exact hsub
    -- K = L'⟮θ⟯
    have hL'θ_top : (IntermediateField.adjoin (↥L') {θ} : IntermediateField (↥L') K) = ⊤ :=
      IntermediateField.adjoin_eq_top_of_adjoin_eq_top F h
    -- FiniteDimensional L' K
    haveI hL'fin : FiniteDimensional (↥L') K := by
      have hf : FiniteDimensional (↥L') (↥(IntermediateField.adjoin (↥L') {θ})) :=
        IntermediateField.adjoin.finiteDimensional hθL'
      rw [hL'θ_top] at hf
      exact (IntermediateField.topEquiv (F := (↥L')) (E := K)).toLinearEquiv.finiteDimensional
    -- Compute finranks via adjoin.finrank
    have hfrL : Module.finrank (↥L) K = (minpoly (↥L) θ).natDegree := by
      have h1 := IntermediateField.adjoin.finrank hθ
      rw [hLθ_top] at h1
      have h2 : Module.finrank (↥L) K =
          Module.finrank (↥L) (↥(⊤ : IntermediateField (↥L) K)) :=
        (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm
      rw [h2, h1]
    have hfrL' : Module.finrank (↥L') K = (minpoly (↥L') θ).natDegree := by
      have h1 := IntermediateField.adjoin.finrank hθL'
      rw [hL'θ_top] at h1
      have h2 : Module.finrank (↥L') K =
          Module.finrank (↥L') (↥(⊤ : IntermediateField (↥L') K)) :=
        (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm
      rw [h2, h1]
    -- minpoly L' θ divides g (as polynomial over L')
    have hdvd : (minpoly (↥L') θ).natDegree ≤ (minpoly (↥L) θ).natDegree := by
      have hgL' := g.toSubring L'.toSubring hg_in_L'
      have hmon : g.Monic := (minpoly.monic hθ).map _
      have hmonL' : (g.toSubring L'.toSubring hg_in_L').Monic :=
        (Polynomial.monic_toSubring _ _ _).mpr hmon
      have hdvd : minpoly (↥L') θ ∣ g.toSubring L'.toSubring hg_in_L' := by
        apply minpoly.dvd
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        erw [g.map_toSubring L'.toSubring]
        rw [Polynomial.eval_map_algebraMap]
        exact minpoly.aeval (↥L) θ
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd hmonL'.ne_zero
      rw [Polynomial.natDegree_toSubring, hg_def, Polynomial.natDegree_map] at hdeg
      exact hdeg
    -- Apply eq_of_le_of_finrank_le'
    refine IntermediateField.eq_of_le_of_finrank_le' hL'_le ?_
    rw [hfrL, hfrL']
    exact hdvd
