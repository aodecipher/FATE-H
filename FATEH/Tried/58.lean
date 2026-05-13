import Mathlib

open IntermediateField
/--
Show that there is at most one extension \( F(\alpha) \) of a field \( F \) such that \( \alpha^4
\in F \), \( \alpha^2 \notin F \), and \( F(\alpha) = F(\alpha^2) \).
-/
theorem exists_eq_adjoin_and_pow_four_mem_bot_and_not_pow_two_mem_bot (F : Type) [Field F] :
    Subsingleton {M : IntermediateField F (AlgebraicClosure F) //
    ∃ α : AlgebraicClosure F, M = F⟮α⟯ ∧ α ^ 4 ∈ (⊥ : IntermediateField F (AlgebraicClosure F)) ∧
    ¬ α ^ 2 ∈ (⊥ : IntermediateField F (AlgebraicClosure F)) ∧ F⟮α⟯ = F⟮α ^ 2⟯} := by
  -- Helper: any α satisfying the conditions yields F⟮α⟯ = F⟮γ⟯ for some γ with γ^2 = -1.
  -- Then any two such γ generate the same intermediate field (γ' = ±γ).
  have key : ∀ β : AlgebraicClosure F,
      β ^ 4 ∈ (⊥ : IntermediateField F (AlgebraicClosure F)) →
      β ^ 2 ∉ (⊥ : IntermediateField F (AlgebraicClosure F)) →
      F⟮β⟯ = F⟮β ^ 2⟯ →
      ∃ γ : AlgebraicClosure F, γ ^ 2 = -1 ∧ F⟮β⟯ = F⟮γ⟯ := by
    intro β hb4 hb2 hbb
    obtain ⟨n, hn⟩ := IntermediateField.mem_bot.mp hb4
    -- β is integral over F
    have hβ_int : IsIntegral F β := by
      refine ⟨Polynomial.X ^ 4 - Polynomial.C n, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C (a := n) (n := 4) (by norm_num)
      · simp [← hn]
    -- β^2 is integral
    have hβ2_int : IsIntegral F (β ^ 2) := hβ_int.pow _
    -- The minpoly of β^2 divides X^2 - C n
    have heval : (Polynomial.aeval (β ^ 2)) (Polynomial.X ^ 2 - Polynomial.C n) = 0 := by
      simp [hn, ← pow_mul]
    have hX2subC_monic : (Polynomial.X ^ 2 - Polynomial.C n : Polynomial F).Monic := by
      exact Polynomial.monic_X_pow_sub_C n (n := 2) (by norm_num)
    have hX2subC_natDeg : (Polynomial.X ^ 2 - Polynomial.C n : Polynomial F).natDegree = 2 := by
      simp
    -- finrank of F⟮β^2⟯ over F is at most 2
    have hβ2_natDeg_le : (minpoly F (β ^ 2)).natDegree ≤ 2 := by
      have hdvd : minpoly F (β ^ 2) ∣ (Polynomial.X ^ 2 - Polynomial.C n) :=
        minpoly.dvd F (β ^ 2) heval
      have hmp_ne : (minpoly F (β ^ 2)) ≠ 0 := minpoly.ne_zero hβ2_int
      have hX2_ne : (Polynomial.X ^ 2 - Polynomial.C n : Polynomial F) ≠ 0 := hX2subC_monic.ne_zero
      calc (minpoly F (β ^ 2)).natDegree
          ≤ (Polynomial.X ^ 2 - Polynomial.C n : Polynomial F).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd hX2_ne
        _ = 2 := hX2subC_natDeg
    -- And at least 2 (since β^2 ∉ ⊥)
    have hβ2_natDeg_ge : 2 ≤ (minpoly F (β ^ 2)).natDegree := by
      by_contra hlt
      push_neg at hlt
      have hmonic := minpoly.monic hβ2_int
      interval_cases h : (minpoly F (β ^ 2)).natDegree
      · -- natDegree = 0 contradicts minpoly ≠ 1
        have hβ2_one : (minpoly F (β ^ 2)) = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero hmonic h
        exact (minpoly.ne_one F (β ^ 2)) hβ2_one
      · -- natDegree = 1 means β^2 ∈ F image
        apply hb2
        rw [IntermediateField.mem_bot]
        refine ⟨-(minpoly F (β ^ 2)).coeff 0, ?_⟩
        have hzero := minpoly.aeval F (β ^ 2)
        have hcoeff1 : (minpoly F (β ^ 2)).coeff 1 = 1 := by
          have := hmonic
          unfold Polynomial.Monic at this
          rw [Polynomial.leadingCoeff, h] at this
          exact this
        have hsum : minpoly F (β ^ 2) =
            Polynomial.C ((minpoly F (β ^ 2)).coeff 0) + Polynomial.X := by
          conv_lhs => rw [(minpoly F (β ^ 2)).as_sum_range_C_mul_X_pow, h]
          rw [show (1 + 1 : ℕ) = 2 from rfl]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
          simp [hcoeff1]
        have hzero' : (Polynomial.aeval (β ^ 2)) (minpoly F (β ^ 2)) = 0 := hzero
        rw [hsum] at hzero'
        simp at hzero'
        -- hzero' : algebraMap F K coeff_0 + β^2 = 0
        rw [map_neg]
        linear_combination -hzero'
    have hβ2_natDeg : (minpoly F (β ^ 2)).natDegree = 2 :=
      le_antisymm hβ2_natDeg_le hβ2_natDeg_ge
    -- Now show finrank F F⟮β⟯ = 2 using F⟮β⟯ = F⟮β^2⟯
    have hβ_finrank : Module.finrank F F⟮β⟯ = 2 := by
      rw [hbb]
      rw [IntermediateField.adjoin.finrank hβ2_int]
      exact hβ2_natDeg
    have hβ_natDeg : (minpoly F β).natDegree = 2 := by
      have := IntermediateField.adjoin.finrank hβ_int
      omega
    -- Extract β^2 = c·β + d from minpoly of β
    set c := -(minpoly F β).coeff 1 with hc_def
    set d := -(minpoly F β).coeff 0 with hd_def
    have hβ_monic : (minpoly F β).Monic := minpoly.monic hβ_int
    have hβ_coeff2 : (minpoly F β).coeff 2 = 1 := by
      have := hβ_monic
      unfold Polynomial.Monic at this
      rw [Polynomial.leadingCoeff, hβ_natDeg] at this
      exact this
    have hβ_eq : β ^ 2 = (algebraMap F (AlgebraicClosure F)) c * β + (algebraMap F (AlgebraicClosure F)) d := by
      have hzero := minpoly.aeval F β
      have hsum : minpoly F β =
          Polynomial.C ((minpoly F β).coeff 0) +
            Polynomial.C ((minpoly F β).coeff 1) * Polynomial.X +
            Polynomial.X ^ 2 := by
        conv_lhs => rw [(minpoly F β).as_sum_range_C_mul_X_pow, hβ_natDeg]
        rw [show (2 + 1 : ℕ) = 3 from rfl]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero]
        simp [hβ_coeff2]
      rw [hsum] at hzero
      simp at hzero
      -- hzero : (algebraMap _ coeff 0) + (algebraMap _ coeff 1) * β + β^2 = 0
      -- Want β^2 = c*β + d where c = -coeff 1, d = -coeff 0
      show β ^ 2 = (algebraMap F (AlgebraicClosure F)) c * β + (algebraMap F (AlgebraicClosure F)) d
      rw [hc_def, hd_def, map_neg, map_neg]
      linear_combination hzero
    -- β^4 = (cβ + d)^2 = c²(cβ+d) + 2cd·β + d²
    --     = (c³ + 2cd)β + (c²d + d²)
    -- Since β^4 ∈ F (= n), and {1, β} is basis (as natDegree minpoly = 2):
    -- coefficient of β must be 0: c³ + 2cd = 0
    -- Coefficient of 1 = n: c²d + d² = n
    -- We use power basis to extract these coefficients.
    -- Actually, since {1, β} is a basis and β^4 - n = (c³+2cd)β + (c²d+d²-n) = 0,
    -- we conclude c³ + 2cd = 0 and c²d + d² = n.
    have hβ4 : β ^ 4 = (algebraMap F (AlgebraicClosure F)) (c^3 + 2*c*d) * β + (algebraMap F (AlgebraicClosure F)) (c^2*d + d^2) := by
      have h2 : β ^ 4 = (β ^ 2) ^ 2 := by ring
      rw [h2, hβ_eq]
      have : ((algebraMap F (AlgebraicClosure F)) c * β + (algebraMap F (AlgebraicClosure F)) d) ^ 2
          = (algebraMap F (AlgebraicClosure F)) c ^ 2 * β ^ 2 + 2 * (algebraMap F (AlgebraicClosure F)) c * (algebraMap F (AlgebraicClosure F)) d * β
            + (algebraMap F (AlgebraicClosure F)) d ^ 2 := by ring
      rw [this, hβ_eq]
      push_cast
      simp [map_ofNat]
      ring
    -- Now use that β^4 = (algebraMap F (AlgebraicClosure F)) n and uniqueness in basis
    have hβ4_eq : (algebraMap F (AlgebraicClosure F)) n =
        (algebraMap F (AlgebraicClosure F)) (c^3 + 2*c*d) * β + (algebraMap F (AlgebraicClosure F)) (c^2*d + d^2) := by
      rw [hn]; exact hβ4
    -- Define power basis on F⟮β⟯
    have pb := IntermediateField.adjoin.powerBasis hβ_int
    -- Linear independence: if a + b·β = 0 then a = b = 0
    -- We need this in K, not F⟮β⟯, but the natural inclusion preserves it.
    -- Actually, let's prove c³ + 2cd = 0 directly.
    have hc3_2cd : c^3 + 2*c*d = 0 := by
      -- From hβ4_eq: A + B·β = 0 in K where A = algebraMap (c²d+d² - n), B = algebraMap (c³+2cd)
      -- This means coefficients are zero (since 1, β linearly independent over F)
      -- We show b = 0 directly: if a + b·β = 0 with b ≠ 0, then β = -a/b ∈ F image, contradiction
      have hindep_b : ∀ (a b : F),
          (algebraMap F (AlgebraicClosure F)) a + (algebraMap F (AlgebraicClosure F)) b * β = 0 → b = 0 := by
        intro a b hab
        by_contra hb_ne
        -- b ≠ 0, so β = -a/b ∈ F image
        have hβ2_in_bot : β ^ 2 ∈ (⊥ : IntermediateField F (AlgebraicClosure F)) := by
          have hβ_in_bot : β ∈ (⊥ : IntermediateField F (AlgebraicClosure F)) := by
            rw [IntermediateField.mem_bot]
            refine ⟨-a / b, ?_⟩
            have hbK : (algebraMap F (AlgebraicClosure F)) b ≠ 0 :=
              fun h => hb_ne ((map_eq_zero (algebraMap F (AlgebraicClosure F))).mp h)
            rw [map_div₀, map_neg]
            field_simp
            linear_combination -hab
          exact pow_mem hβ_in_bot 2
        exact hb2 hβ2_in_bot
      have heq : (algebraMap F (AlgebraicClosure F)) ((c^2*d + d^2) - n) +
          (algebraMap F (AlgebraicClosure F)) (c^3 + 2*c*d) * β = 0 := by
        rw [map_sub]
        linear_combination -hβ4_eq
      exact hindep_b _ _ heq
    -- c · (c^2 + 2d) = 0
    have hc_factor : c * (c^2 + 2*d) = 0 := by linear_combination hc3_2cd
    -- Case analysis
    rcases mul_eq_zero.mp hc_factor with hc_zero | hc2_2d_zero
    · -- c = 0: then β^2 = d ∈ F, contradiction
      exfalso
      apply hb2
      rw [IntermediateField.mem_bot]
      refine ⟨d, ?_⟩
      rw [hβ_eq, hc_zero]
      simp
    · -- c^2 + 2d = 0, so 2d = -c^2
      have h2d : 2 * d = -c^2 := by linear_combination hc2_2d_zero
      -- c ≠ 0 (else from hc_factor and c=0 we get back to first case; but
      -- more importantly we need c ≠ 0 to define γ)
      have hc_ne : c ≠ 0 := by
        intro hc_zero
        apply hb2
        rw [IntermediateField.mem_bot]
        refine ⟨d, ?_⟩
        rw [hβ_eq, hc_zero]
        simp
      -- 2 ≠ 0 in F: from c^2 ≠ 0 and 2d = -c^2, if 2 = 0 then -c^2 = 0, c = 0, contradiction
      have h2_ne : (2 : F) ≠ 0 := by
        intro h2_zero
        have hneg_c2 : -c^2 = 0 := by
          rw [← h2d]; rw [show (2 : F) = 0 from h2_zero]; ring
        have hc2 : c^2 = 0 := by linear_combination -hneg_c2
        have hc_eq : c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hc2
        exact hc_ne hc_eq
      -- Now define γ
      use (2 * β - (algebraMap F (AlgebraicClosure F)) c) / (algebraMap F (AlgebraicClosure F)) c
      constructor
      · -- γ^2 = -1
        have hcK_ne : (algebraMap F (AlgebraicClosure F)) c ≠ 0 := by
          intro h
          exact hc_ne ((map_eq_zero (algebraMap F (AlgebraicClosure F))).mp h)
        rw [div_pow]
        have h2K : (2 * β - (algebraMap F (AlgebraicClosure F)) c) ^ 2 =
            4 * β^2 - 4 * (algebraMap F (AlgebraicClosure F)) c * β + (algebraMap F (AlgebraicClosure F)) c ^ 2 := by ring
        rw [h2K, hβ_eq]
        -- numerator = 4(cβ+d) - 4cβ + c^2 = 4d + c^2
        have hnum : 4 * ((algebraMap F (AlgebraicClosure F)) c * β + (algebraMap F (AlgebraicClosure F)) d) -
            4 * (algebraMap F (AlgebraicClosure F)) c * β + (algebraMap F (AlgebraicClosure F)) c ^ 2
            = 4 * (algebraMap F (AlgebraicClosure F)) d + (algebraMap F (AlgebraicClosure F)) c ^ 2 := by ring
        rw [hnum]
        -- 4d + c^2 = 2(2d) + c^2 = 2(-c^2) + c^2 = -c^2
        have hsimp : 4 * (algebraMap F (AlgebraicClosure F)) d + (algebraMap F (AlgebraicClosure F)) c ^ 2
            = -(algebraMap F (AlgebraicClosure F)) c ^ 2 := by
          have hF : (4 : F) * d + c^2 = -c^2 := by linear_combination 2 * h2d
          have h4 : (4 : AlgebraicClosure F) = (algebraMap F (AlgebraicClosure F)) (4 : F) := by
            rw [map_ofNat]
          rw [h4, ← map_mul, ← map_pow, ← map_neg, ← map_add]
          congr 1
        rw [hsimp]
        field_simp
      · -- F⟮β⟯ = F⟮γ⟯
        -- γ ∈ F⟮β⟯, β ∈ F⟮γ⟯
        apply le_antisymm
        · rw [IntermediateField.adjoin_simple_le_iff]
          -- show β ∈ F⟮γ⟯
          -- γ = (2β - c)/c, so β = c(γ+1)/2
          set γ := (2 * β - (algebraMap F (AlgebraicClosure F)) c) / (algebraMap F (AlgebraicClosure F)) c with hγ_def
          have hcK_ne : (algebraMap F (AlgebraicClosure F)) c ≠ 0 := by
            intro h; exact hc_ne ((map_eq_zero (algebraMap F (AlgebraicClosure F))).mp h)
          have h2K_ne : (2 : AlgebraicClosure F) ≠ 0 := by
            intro h
            apply h2_ne
            have h4 : (algebraMap F (AlgebraicClosure F)) (2 : F) = 0 := by
              rw [map_ofNat]; exact h
            exact (map_eq_zero (algebraMap F (AlgebraicClosure F))).mp h4
          have hβ_eq_γ : β = (algebraMap F (AlgebraicClosure F)) c * (γ + 1) / 2 := by
            rw [hγ_def]
            field_simp
            ring
          rw [hβ_eq_γ]
          have hc_in : (algebraMap F (AlgebraicClosure F)) c ∈ F⟮γ⟯ := IntermediateField.algebraMap_mem F⟮γ⟯ c
          have h2_in : (2 : AlgebraicClosure F) ∈ F⟮γ⟯ := by
            have h2eq : (2 : AlgebraicClosure F) = (algebraMap F (AlgebraicClosure F)) (2 : F) := by
              rw [map_ofNat]
            rw [h2eq]
            exact IntermediateField.algebraMap_mem F⟮γ⟯ 2
          have hγ_in : γ ∈ F⟮γ⟯ := IntermediateField.mem_adjoin_simple_self F γ
          have h1_in : (1 : AlgebraicClosure F) ∈ F⟮γ⟯ := one_mem _
          exact div_mem (mul_mem hc_in (add_mem hγ_in h1_in)) h2_in
        · rw [IntermediateField.adjoin_simple_le_iff]
          -- show γ ∈ F⟮β⟯
          have hβ_in : β ∈ F⟮β⟯ := IntermediateField.mem_adjoin_simple_self F β
          have hcK_in : (algebraMap F (AlgebraicClosure F)) c ∈ F⟮β⟯ := IntermediateField.algebraMap_mem F⟮β⟯ c
          have h2_in : (2 : AlgebraicClosure F) ∈ F⟮β⟯ := by
            have h2eq : (2 : AlgebraicClosure F) = (algebraMap F (AlgebraicClosure F)) (2 : F) := by
              rw [map_ofNat]
            rw [h2eq]
            exact IntermediateField.algebraMap_mem F⟮β⟯ 2
          exact div_mem (sub_mem (mul_mem h2_in hβ_in) hcK_in) hcK_in
  refine ⟨fun ⟨M, α, hMα, h1α, h2α, h3α⟩ ⟨M', α', hMα', h1α', h2α', h3α'⟩ => Subtype.ext ?_⟩
  show M = M'
  obtain ⟨γ, hγ, hFγ⟩ := key α h1α h2α h3α
  obtain ⟨γ', hγ', hFγ'⟩ := key α' h1α' h2α' h3α'
  rw [hMα, hMα', hFγ, hFγ']
  -- Now show F⟮γ⟯ = F⟮γ'⟯ since γ' = ±γ
  have h1 : (γ - γ') * (γ + γ') = 0 := by
    have h2 : γ ^ 2 - γ' ^ 2 = 0 := by rw [hγ, hγ']; ring
    linear_combination h2
  rcases mul_eq_zero.mp h1 with h | h
  · rw [sub_eq_zero] at h; rw [h]
  · rw [add_eq_zero_iff_eq_neg] at h
    rw [h]
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact neg_mem (IntermediateField.mem_adjoin_simple_self F γ')
    · have : -(-γ') ∈ F⟮-γ'⟯ := neg_mem (IntermediateField.mem_adjoin_simple_self F (-γ'))
      simpa using this
