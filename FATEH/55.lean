import Mathlib

open IntermediateField Module Polynomial

/-- For a unit `a : Kˣ`, `IsSquare a ↔ IsSquare a.1`. -/
private lemma isSquare_units_iff_val {K : Type*} [Field K] (a : Kˣ) :
    IsSquare a ↔ IsSquare a.1 := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.1, by rw [show (a : K) = (r * r : Kˣ).1 from by rw [← hr], Units.val_mul]⟩
  · rintro ⟨r, hr⟩
    have hr_ne : r ≠ 0 := fun hr0 => a.ne_zero (by rw [hr, hr0]; simp)
    refine ⟨Units.mk0 r hr_ne, Units.ext (show a.1 = r * r from hr)⟩

/-- minpoly K x = X^2 - C a.1 when x² = a (a non-square unit). -/
private lemma minpoly_sq_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a : Kˣ} {x : L} (hxa : x ^ 2 = algebraMap K L a.1) (ha : ¬ IsSquare a) :
    minpoly K x = X^2 - C a.1 := by
  have hx_root : aeval x ((X^2 - C a.1) : K[X]) = 0 := by simp [hxa]
  have hp_irr : Irreducible ((X^2 - C a.1) : K[X]) := by
    apply (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).mpr
    intro c hc
    apply ha
    rw [isSquare_units_iff_val]
    exact ⟨c, by rw [show c * c = c^2 from (sq c).symm, hc]⟩
  exact (minpoly.eq_of_irreducible_of_monic hp_irr hx_root
    (monic_X_pow_sub_C _ (by norm_num : (2:ℕ) ≠ 0))).symm

/-- For y ∈ K⟮x⟯ with x² = a (a non-square), there exist u, v ∈ K with y = u + v·x. -/
private lemma exists_decomp_of_mem_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a : Kˣ} {x : L} (hxa : x ^ 2 = algebraMap K L a.1) (ha : ¬ IsSquare a)
    {y : L} (hy : y ∈ K⟮x⟯) :
    ∃ u v : K, y = algebraMap K L u + algebraMap K L v * x := by
  have hx_root : aeval x ((X^2 - C a.1) : K[X]) = 0 := by simp [hxa]
  have hx_int : IsIntegral K x :=
    ⟨X^2 - C a.1, monic_X_pow_sub_C _ (by norm_num : (2:ℕ) ≠ 0), hx_root⟩
  have hmin_x : minpoly K x = X^2 - C a.1 := minpoly_sq_eq hxa ha
  have hp_monic : (minpoly K x).Monic := minpoly.monic hx_int
  have hy_alg : y ∈ Algebra.adjoin K ({x} : Set L) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_integral hx_int]; exact hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_alg
  obtain ⟨p, hp⟩ := hy_alg
  set r := p %ₘ minpoly K x with hr_def
  have hr_deg : r.degree < (minpoly K x).degree := degree_modByMonic_lt p hp_monic
  have hp_deg : (minpoly K x).natDegree = 2 := by
    rw [hmin_x, natDegree_X_pow_sub_C]
  have hp_ne_one : minpoly K x ≠ 1 := by
    intro h; rw [h, natDegree_one] at hp_deg; omega
  have hr_natDeg : r.natDegree ≤ 1 := by
    have h1 : (p %ₘ minpoly K x).natDegree < (minpoly K x).natDegree :=
      Polynomial.natDegree_modByMonic_lt p hp_monic hp_ne_one
    rw [← hr_def] at h1
    omega
  obtain ⟨v, u, huv⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hr_natDeg
  have h_p_div : p = minpoly K x * (p /ₘ minpoly K x) + r := by
    have h := modByMonic_add_div p hp_monic
    show p = minpoly K x * (p /ₘ minpoly K x) + r
    linear_combination -h
  have h_aeval_p : aeval x p = aeval x r := by
    conv_lhs => rw [h_p_div]
    simp [minpoly.aeval]
  have h_aeval_r : aeval x r = algebraMap K L u + algebraMap K L v * x := by
    rw [huv]
    simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    ring
  refine ⟨u, v, ?_⟩
  rw [← hp]
  show aeval x p = algebraMap K L u + algebraMap K L v * x
  rw [h_aeval_p, h_aeval_r]

/--
Let $K$ be a field with $\operatorname{char}(K) \neq 2$. Consider a Galois extension $L/K$.
Show that $\operatorname{Gal}(L/K) \cong (\mathbb{Z}/2\mathbb{Z})^2$ if and only if
the extensions $L/K$ has the form $L = K(\sqrt{a}, \sqrt{b})$ for $a, b \in K^\times$ such that
$a$, $b$, and $a/b$ are nonsquares in $K^\times$.
-/
theorem exists_pow_two_eq_algebraMap_and_adjoin_eq_top {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (hK : ¬ CharP K 2) : IsKleinFour (L ≃ₐ[K] L) ↔
    ∃ a b : Kˣ, ∃ x y : L, x ^ 2 = algebraMap K L a.1 ∧ y ^ 2 = algebraMap K L b.1 ∧
    K⟮x, y⟯ = ⊤ ∧ ¬IsSquare a ∧ ¬IsSquare b ∧ ¬IsSquare (a / b) := by
  have h2K : (2 : K) ≠ 0 := by
    intro h2
    apply hK
    rw [show (2 : K) = ((2 : ℕ) : K) from by norm_num] at h2
    exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
  refine ⟨fun hKlein => ?_, fun ⟨a, b, x, y, hxa, hyb, hxytop, ha, hb, hab⟩ => ?_⟩
  · -- Forward direction
    sorry
  · -- ============= Reverse direction =============
    have ha_ne : (a.1 : K) ≠ 0 := a.ne_zero
    have hb_ne : (b.1 : K) ≠ 0 := b.ne_zero
    have ha1_ne : (algebraMap K L a.1) ≠ 0 := fun h =>
      ha_ne ((FaithfulSMul.algebraMap_injective K L) (by rw [h]; simp))
    have hb1_ne : (algebraMap K L b.1) ≠ 0 := fun h =>
      hb_ne ((FaithfulSMul.algebraMap_injective K L) (by rw [h]; simp))
    have hx_ne : x ≠ 0 := fun h => ha1_ne (by rw [← hxa, h]; ring)
    have hy_ne : y ≠ 0 := fun h => hb1_ne (by rw [← hyb, h]; ring)
    have hx_root : aeval x ((X^2 - C a.1) : K[X]) = 0 := by simp [hxa]
    have hx_int : IsIntegral K x :=
      ⟨X^2 - C a.1, monic_X_pow_sub_C _ (by norm_num : (2:ℕ) ≠ 0), hx_root⟩
    have hy_root : aeval y ((X^2 - C b.1) : K[X]) = 0 := by simp [hyb]
    have hy_int : IsIntegral K y :=
      ⟨X^2 - C b.1, monic_X_pow_sub_C _ (by norm_num : (2:ℕ) ≠ 0), hy_root⟩
    have hmin_x : minpoly K x = X^2 - C a.1 := minpoly_sq_eq hxa ha
    have hKx_rank : Module.finrank K K⟮x⟯ = 2 := by
      rw [IntermediateField.adjoin.finrank hx_int, hmin_x, natDegree_X_pow_sub_C]
    -- Step: y ∉ K⟮x⟯
    have hy_notin : y ∉ K⟮x⟯ := by
      intro hy_in
      obtain ⟨u, v, h_y_eq⟩ := exists_decomp_of_mem_adjoin hxa ha hy_in
      have h_y_sq : algebraMap K L b.1 = algebraMap K L (u^2 + v^2 * a.1) +
          algebraMap K L (2 * u * v) * x := by
        rw [← hyb, h_y_eq]
        rw [show ((algebraMap K L) u + (algebraMap K L) v * x)^2 =
            (algebraMap K L u)^2 + (algebraMap K L v)^2 * x^2 +
            2 * (algebraMap K L u) * (algebraMap K L v) * x from by ring]
        rw [hxa]
        rw [show (algebraMap K L) (u^2 + v^2 * a.1) =
              (algebraMap K L u)^2 + (algebraMap K L v)^2 * (algebraMap K L a.1) from by
            simp [map_add, map_mul, map_pow]]
        rw [show (algebraMap K L) (2 * u * v) =
              2 * (algebraMap K L u) * (algebraMap K L v) from by
            simp [map_mul, map_ofNat]]
      have hx_notin_K : x ∉ (⊥ : IntermediateField K L) := by
        intro hx_in
        rw [IntermediateField.mem_bot] at hx_in
        obtain ⟨c, hc⟩ := hx_in
        apply ha
        rw [isSquare_units_iff_val]
        refine ⟨c, ?_⟩
        have h : (algebraMap K L) (a.1) = (algebraMap K L) (c * c) := by
          rw [← hxa, ← hc]; push_cast; ring
        exact (FaithfulSMul.algebraMap_injective K L) h
      have hcoeff : 2 * u * v = 0 := by
        by_contra h2uv_ne
        have h_2uv_L : algebraMap K L (2 * u * v) ≠ 0 := fun h =>
          h2uv_ne ((FaithfulSMul.algebraMap_injective K L) (by rw [h]; simp))
        have hcalc : algebraMap K L (b.1 - (u^2 + v^2 * a.1)) =
            algebraMap K L (2 * u * v) * x := by
          rw [map_sub]; linear_combination h_y_sq
        apply hx_notin_K
        have hx_eq : x = algebraMap K L ((b.1 - (u^2 + v^2 * a.1)) * (2 * u * v)⁻¹) := by
          rw [map_mul, map_inv₀]
          rw [show algebraMap K L (b.1 - (u^2 + v^2 * a.1)) * (algebraMap K L (2 * u * v))⁻¹ =
              (algebraMap K L (2 * u * v) * x) * (algebraMap K L (2 * u * v))⁻¹ from by rw [hcalc]]
          rw [mul_comm (algebraMap K L (2 * u * v)) x, mul_assoc,
              mul_inv_cancel₀ h_2uv_L, mul_one]
        rw [hx_eq]
        exact IntermediateField.algebraMap_mem _ _
      have hcoeff_const : u^2 + v^2 * a.1 = b.1 := by
        have h0 : algebraMap K L (2 * u * v) = 0 := by rw [hcoeff]; simp
        rw [h0, zero_mul, add_zero] at h_y_sq
        exact ((FaithfulSMul.algebraMap_injective K L) h_y_sq).symm
      have h_uv : u * v = 0 := by
        have h2uv : 2 * (u * v) = 0 := by linear_combination hcoeff
        rcases mul_eq_zero.mp h2uv with h2eq | huv
        · exact absurd h2eq h2K
        · exact huv
      rcases mul_eq_zero.mp h_uv with hu | hv
      · -- u = 0: a/b = 1/v² is square
        rw [hu] at hcoeff_const
        have hva : v^2 * a.1 = b.1 := by linear_combination hcoeff_const
        have hv_ne : v ≠ 0 := fun hv0 => by
          rw [hv0] at hva; simp at hva; exact hb_ne hva.symm
        apply hab
        rw [isSquare_units_iff_val]
        refine ⟨v⁻¹, ?_⟩
        show (a / b).1 = v⁻¹ * v⁻¹
        rw [Units.val_div_eq_div_val]
        have hv2_eq : v^2 = b.1 / a.1 := by
          field_simp; linear_combination hva
        rw [show v⁻¹ * v⁻¹ = (v^2)⁻¹ from by rw [show v^2 = v * v from sq v]; field_simp,
            hv2_eq]
        field_simp
      · rw [hv] at hcoeff_const
        simp at hcoeff_const
        apply hb
        rw [isSquare_units_iff_val]
        exact ⟨u, by rw [show u * u = u^2 from (sq u).symm]; exact hcoeff_const.symm⟩
    -- Step: [L:K] = 4
    haveI hKxFin : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx_int
    haveI hKxyFin : FiniteDimensional K K⟮x, y⟯ :=
      IntermediateField.finiteDimensional_adjoin_pair hx_int hy_int
    have hy_int_Kx : IsIntegral K⟮x⟯ y := IsIntegral.tower_top (R := K) hy_int
    have hmin_y_Kx : minpoly K⟮x⟯ y = X^2 - C ((algebraMap K K⟮x⟯) b.1) := by
      have hy_root_Kx : aeval y ((X^2 - C ((algebraMap K K⟮x⟯) b.1)) : K⟮x⟯[X]) = 0 := by
        simp only [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
        show y^2 - (algebraMap K⟮x⟯ L) ((algebraMap K K⟮x⟯) b.1) = 0
        rw [← IsScalarTower.algebraMap_apply, hyb]; ring
      have hp_irr : Irreducible ((X^2 - C ((algebraMap K K⟮x⟯) b.1)) : K⟮x⟯[X]) := by
        apply (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).mpr
        intro c hc
        apply hy_notin
        have hc_sq : ((algebraMap K⟮x⟯ L) c) ^ 2 = algebraMap K L b.1 := by
          rw [← map_pow, hc, ← IsScalarTower.algebraMap_apply]
        have hroots : (y - (algebraMap K⟮x⟯ L) c) * (y + (algebraMap K⟮x⟯ L) c) = 0 := by
          have h1 : y^2 = ((algebraMap K⟮x⟯ L) c)^2 := by rw [hc_sq, hyb]
          linear_combination h1
        rcases mul_eq_zero.mp hroots with h1 | h1
        · have hyEq : y = (algebraMap K⟮x⟯ L) c := by linear_combination h1
          rw [hyEq]; exact SetLike.coe_mem c
        · have hyEq : y = -(algebraMap K⟮x⟯ L) c := by linear_combination h1
          rw [hyEq]; exact neg_mem (SetLike.coe_mem c)
      have hp_monic : ((X^2 - C ((algebraMap K K⟮x⟯) b.1)) : K⟮x⟯[X]).Monic :=
        monic_X_pow_sub_C _ (by norm_num : (2:ℕ) ≠ 0)
      exact (minpoly.eq_of_irreducible_of_monic hp_irr hy_root_Kx hp_monic).symm
    haveI hKxyFin' : FiniteDimensional K⟮x⟯ K⟮x⟯⟮y⟯ :=
      IntermediateField.adjoin.finiteDimensional hy_int_Kx
    have hKxy_rank : Module.finrank K⟮x⟯ K⟮x⟯⟮y⟯ = 2 := by
      rw [IntermediateField.adjoin.finrank hy_int_Kx, hmin_y_Kx, natDegree_X_pow_sub_C]
    have hxy_eq : K⟮x⟯⟮y⟯.restrictScalars K = K⟮x, y⟯ :=
      IntermediateField.adjoin_simple_adjoin_simple K x y
    have hL_rank : Module.finrank K L = 4 := by
      have htw := Module.finrank_mul_finrank K K⟮x⟯ K⟮x⟯⟮y⟯
      rw [hKxy_rank, hKx_rank] at htw
      have h1 : Module.finrank K (K⟮x⟯⟮y⟯ : IntermediateField K⟮x⟯ L) = 4 := by omega
      have h2 : Module.finrank K (K⟮x⟯⟮y⟯.restrictScalars K) = 4 := h1
      rw [hxy_eq] at h2
      have h3 : Module.finrank K (⊤ : IntermediateField K L) = 4 := by rw [← hxytop]; exact h2
      rw [← IntermediateField.finrank_top']; exact h3
    haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (by rw [hL_rank]; norm_num)
    have hGalCard : Nat.card (L ≃ₐ[K] L) = 4 := by
      rw [IsGalois.card_aut_eq_finrank K L]; exact hL_rank
    -- σ(x) = ±x and σ(y) = ±y
    have hσx : ∀ σ : L ≃ₐ[K] L, σ x = x ∨ σ x = -x := by
      intro σ
      have h : (σ x)^2 = x^2 := by
        rw [← map_pow, hxa, AlgEquiv.commutes, ← hxa]
      have hd : (σ x - x) * (σ x + x) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hd with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    have hσy : ∀ σ : L ≃ₐ[K] L, σ y = y ∨ σ y = -y := by
      intro σ
      have h : (σ y)^2 = y^2 := by
        rw [← map_pow, hyb, AlgEquiv.commutes, ← hyb]
      have hd : (σ y - y) * (σ y + y) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hd with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    have hσ2x : ∀ σ : L ≃ₐ[K] L, σ (σ x) = x := by
      intro σ
      rcases hσx σ with hx | hx
      · rw [hx]; exact hx
      · rw [hx, map_neg, hx]; ring
    have hσ2y : ∀ σ : L ≃ₐ[K] L, σ (σ y) = y := by
      intro σ
      rcases hσy σ with hy | hy
      · rw [hy]; exact hy
      · rw [hy, map_neg, hy]; ring
    -- σ * σ = 1 using forall_mem_adjoin_smul_eq_self_iff
    have hσ_sq_id : ∀ σ : L ≃ₐ[K] L, σ * σ = 1 := by
      intro σ
      apply AlgEquiv.ext
      intro z
      -- Use the fact that σ² fixes generators {x, y} of L
      have h_pair : ∀ w ∈ ({x, y} : Set L), (σ * σ) • w = w := by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with hwx | hwy
        · show (σ * σ) w = w
          rw [hwx]; exact hσ2x σ
        · show (σ * σ) w = w
          rw [hwy]; exact hσ2y σ
      have hall : ∀ w ∈ IntermediateField.adjoin K ({x, y} : Set L), (σ * σ) • w = w :=
        (IntermediateField.forall_mem_adjoin_smul_eq_self_iff K (σ * σ)).mpr h_pair
      have hzL : z ∈ K⟮x, y⟯ := by rw [hxytop]; trivial
      have hzAdj : z ∈ IntermediateField.adjoin K ({x, y} : Set L) := hzL
      have := hall z hzAdj
      show (σ * σ) z = (1 : L ≃ₐ[K] L) z
      simpa using this
    -- exponent = 2
    have hExp : Monoid.exponent (L ≃ₐ[K] L) = 2 := by
      have hExpDvd : Monoid.exponent (L ≃ₐ[K] L) ∣ 2 := by
        rw [Monoid.exponent_dvd]
        intro σ
        have : σ ^ 2 = 1 := by rw [sq]; exact hσ_sq_id σ
        exact orderOf_dvd_of_pow_eq_one this
      have hExpNonzero : Monoid.exponent (L ≃ₐ[K] L) ≠ 0 := by
        intro hzero
        rw [Monoid.exponent_eq_zero_iff] at hzero
        apply hzero
        exact ⟨2, by norm_num, fun σ => by rw [pow_two]; exact hσ_sq_id σ⟩
      have hExpNeOne : Monoid.exponent (L ≃ₐ[K] L) ≠ 1 := by
        intro hone
        haveI : Subsingleton (L ≃ₐ[K] L) := ⟨fun a b => by
          have ha := Monoid.pow_exponent_eq_one a
          have hb := Monoid.pow_exponent_eq_one b
          rw [hone, pow_one] at ha hb
          rw [ha, hb]⟩
        have : Nat.card (L ≃ₐ[K] L) = 1 := by
          rw [Nat.card_eq_one_iff_unique]; exact ⟨inferInstance, ⟨1⟩⟩
        omega
      -- exponent ∣ 2, ≠ 0, ≠ 1, so = 2
      rcases Nat.eq_zero_or_pos (Monoid.exponent (L ≃ₐ[K] L)) with h | h
      · exact absurd h hExpNonzero
      have hle : Monoid.exponent (L ≃ₐ[K] L) ≤ 2 := Nat.le_of_dvd (by norm_num) hExpDvd
      interval_cases (Monoid.exponent (L ≃ₐ[K] L))
      · exact absurd rfl hExpNeOne
      · rfl
    exact ⟨hGalCard, hExp⟩
