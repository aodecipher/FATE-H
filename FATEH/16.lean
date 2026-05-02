import Mathlib

open MvPolynomial Ideal
/--
Let \( R \) be an integral domain and let \( i, j \) be relatively prime integers. Prove that the ideal \( (x^i - y^j) \) is a prime ideal in \( R[x, y] \).
-/
theorem span_pow_sub_pow_isPrime_of_coprime {R : Type} [CommRing R] [IsDomain R] {i j : ℕ}
    (hi : i > 0) (hj : j > 0) (h : Nat.Coprime i j) :
    (span {(X 0 ^ i - X 1 ^ j : MvPolynomial (Fin 2) R)}).IsPrime := by
  classical
  -- Define φ : MvPolynomial (Fin 2) R →+* R[t]: X 0 ↦ t^j, X 1 ↦ t^i.
  let f : Fin 2 → Polynomial R := fun k => Polynomial.X ^ (if k = 0 then j else i)
  let φ : MvPolynomial (Fin 2) R →+* Polynomial R := MvPolynomial.eval₂Hom Polynomial.C f
  have hf0 : f 0 = Polynomial.X ^ j := by simp [f]
  have hf1 : f 1 = Polynomial.X ^ i := by simp [f]
  have hφ_X0 : φ (X 0) = Polynomial.X ^ j := by
    show MvPolynomial.eval₂Hom Polynomial.C f (X 0) = _
    rw [MvPolynomial.eval₂Hom_X', hf0]
  have hφ_X1 : φ (X 1) = Polynomial.X ^ i := by
    show MvPolynomial.eval₂Hom Polynomial.C f (X 1) = _
    rw [MvPolynomial.eval₂Hom_X', hf1]
  -- φ kills the generator x_0^i - x_1^j.
  have hφ_gen : φ ((X 0)^i - (X 1)^j : MvPolynomial (Fin 2) R) = 0 := by
    rw [map_sub, map_pow, map_pow, hφ_X0, hφ_X1, ← pow_mul, ← pow_mul, mul_comm i j, sub_self]
  -- Reduce: prove ker φ = span {x_0^i - x_1^j}.
  suffices h_eq : RingHom.ker φ = span ({(X 0)^i - (X 1)^j} : Set (MvPolynomial (Fin 2) R)) by
    rw [← h_eq]
    exact RingHom.ker_isPrime φ
  refine le_antisymm ?_ ?_
  · -- HARD direction: ker φ ⊆ span.
    -- Strategy: use finSuccEquiv to view R[x_0, x_1] as A[Y] with A = MvPolynomial (Fin 1) R.
    -- The polynomial x_0^i - x_1^j becomes monic g = Y^i - C(x^j) of degree i in Y.
    -- Use modByMonic to decompose: E p = g * q + r with deg r < i.
    -- Show ψ(r) = 0, where ψ extends ψ_A : A → R[t], x ↦ t^i, by Y ↦ t^j.
    -- The key residue lemma: ψ restricted to "deg < i" is injective, hence r = 0.
    -- Hence g | E p, hence (x_0^i - x_1^j) | p.
    intro p hp
    have hp0 : φ p = 0 := hp
    let E : MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 1) R) :=
      MvPolynomial.finSuccEquiv R 1
    let ψ_A : MvPolynomial (Fin 1) R →+* Polynomial R :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 => Polynomial.X ^ i)
    let ψ : Polynomial (MvPolynomial (Fin 1) R) →+* Polynomial R :=
      Polynomial.eval₂RingHom ψ_A (Polynomial.X ^ j)
    let g : Polynomial (MvPolynomial (Fin 1) R) :=
      (Polynomial.X : Polynomial (MvPolynomial (Fin 1) R)) ^ i -
        Polynomial.C ((MvPolynomial.X (0 : Fin 1)) ^ j)
    have hg_monic : g.Monic := Polynomial.monic_X_pow_sub_C _ hi.ne'
    have hg_natDeg : g.natDegree = i := Polynomial.natDegree_X_pow_sub_C
    -- E maps the generator to g.
    have hE_X0 : E (X (0 : Fin 2)) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hE_X1 : E (X (1 : Fin 2)) = Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
      show MvPolynomial.finSuccEquiv R 1 (X 1) = _
      have : (1 : Fin 2) = Fin.succ 0 := rfl
      rw [this]
      exact MvPolynomial.finSuccEquiv_X_succ
    have hE_gen : E ((X 0)^i - (X 1)^j : MvPolynomial (Fin 2) R) = g := by
      show MvPolynomial.finSuccEquiv R 1 ((X 0)^i - (X 1)^j) = g
      rw [map_sub, map_pow, map_pow, hE_X0, hE_X1]
      show Polynomial.X ^ i - Polynomial.C (MvPolynomial.X (0 : Fin 1)) ^ j =
        Polynomial.X ^ i - Polynomial.C ((MvPolynomial.X (0 : Fin 1)) ^ j)
      rw [← Polynomial.C_pow]
    -- φ = ψ ∘ E.
    have hφ_eq : ∀ x : MvPolynomial (Fin 2) R, φ x = ψ (E x) := by
      have h_alg_hom : (φ : MvPolynomial (Fin 2) R →+* Polynomial R) =
          ψ.comp (E : MvPolynomial (Fin 2) R →+* Polynomial (MvPolynomial (Fin 1) R)) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          show MvPolynomial.eval₂Hom Polynomial.C f (MvPolynomial.C r) =
            ψ (E (MvPolynomial.C r))
          rw [MvPolynomial.eval₂Hom_C]
          have hEC : E (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
            show MvPolynomial.finSuccEquiv R 1 (MvPolynomial.C r) = _
            rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]; rfl
          rw [hEC]
          show Polynomial.C r = Polynomial.eval₂ ψ_A (Polynomial.X ^ j)
            (Polynomial.C (MvPolynomial.C r))
          rw [Polynomial.eval₂_C]
          show Polynomial.C r = MvPolynomial.eval₂Hom Polynomial.C _ (MvPolynomial.C r)
          rw [MvPolynomial.eval₂Hom_C]
        · intro k
          fin_cases k
          · show φ (X 0) = ψ (E (X 0))
            rw [hφ_X0, hE_X0]
            show Polynomial.X ^ j = Polynomial.eval₂ ψ_A (Polynomial.X ^ j) Polynomial.X
            rw [Polynomial.eval₂_X]
          · show φ (X 1) = ψ (E (X 1))
            rw [hφ_X1, hE_X1]
            show Polynomial.X ^ i = Polynomial.eval₂ ψ_A (Polynomial.X ^ j)
              (Polynomial.C (MvPolynomial.X (0 : Fin 1)))
            rw [Polynomial.eval₂_C]
            show Polynomial.X ^ i = MvPolynomial.eval₂Hom Polynomial.C _ (MvPolynomial.X 0)
            rw [MvPolynomial.eval₂Hom_X']
      intro x
      have := congr_fun (congr_arg (fun (h : _ →+* _) => (h : _ → _)) h_alg_hom) x
      exact this
    -- ψ kills g.
    have hψ_g : ψ g = 0 := by
      show Polynomial.eval₂ ψ_A (Polynomial.X ^ j) g = 0
      show Polynomial.eval₂ ψ_A (Polynomial.X ^ j)
        (Polynomial.X ^ i - Polynomial.C ((MvPolynomial.X (0 : Fin 1)) ^ j)) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hψA_X : ψ_A (MvPolynomial.X (0 : Fin 1)) = Polynomial.X ^ i := by
        show MvPolynomial.eval₂Hom Polynomial.C _ (MvPolynomial.X 0) = _
        rw [MvPolynomial.eval₂Hom_X']
      rw [map_pow, hψA_X, ← pow_mul, ← pow_mul, mul_comm i j, sub_self]
    -- modByMonic decomposition: E p = g * q + r with deg r < i.
    let r : Polynomial (MvPolynomial (Fin 1) R) := E p %ₘ g
    let q : Polynomial (MvPolynomial (Fin 1) R) := E p /ₘ g
    have hEp_decomp : E p = r + g * q := by
      have := Polynomial.modByMonic_add_div (E p) hg_monic
      linear_combination -this
    -- ψ(E p) = 0 since φ(p) = 0.
    have hψ_Ep : ψ (E p) = 0 := by rw [← hφ_eq]; exact hp0
    -- Therefore ψ(r) = 0.
    have hψ_r : ψ r = 0 := by
      have h1 : ψ (E p) = ψ r + ψ (g * q) := by rw [hEp_decomp, map_add]
      rw [hψ_Ep, map_mul, hψ_g, zero_mul, add_zero] at h1
      exact h1.symm
    -- r has natDegree < i.
    have hr_natDeg : r.natDegree < i := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]; exact hi
      · have h1 : r.degree < g.degree := Polynomial.degree_modByMonic_lt (E p) hg_monic
        rw [Polynomial.degree_eq_natDegree hr0,
            Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_natDeg] at h1
        exact_mod_cast h1
    -- KEY LEMMA: ψ(r) = 0 and natDegree r < i implies r = 0.
    -- Helper: every m : Fin 1 →₀ ℕ equals Finsupp.single 0 (m 0).
    have hsingle : ∀ m : Fin 1 →₀ ℕ, m = Finsupp.single 0 (m 0) := by
      intro m
      apply Finsupp.ext
      intro x
      fin_cases x
      simp
    -- Step 1: ψ_A applied to a monomial gives a Polynomial monomial.
    have hψA_monomial : ∀ (m : Fin 1 →₀ ℕ) (a : R),
        ψ_A (MvPolynomial.monomial m a) = Polynomial.C a * Polynomial.X ^ (i * (m 0)) := by
      intro m a
      show MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 => Polynomial.X ^ i)
        (MvPolynomial.monomial m a) = _
      rw [MvPolynomial.eval₂Hom_monomial]
      conv_lhs => rw [hsingle m]
      rw [Finsupp.prod_single_index (by simp), pow_mul]
    -- Step 2: For any c ∈ A, the coefficient of ψ_A(c) at i*k equals MvPolynomial coeff.
    have hψA_coeff : ∀ (c : MvPolynomial (Fin 1) R) (k : ℕ),
        Polynomial.coeff (ψ_A c) (i * k) =
        MvPolynomial.coeff (Finsupp.single 0 k) c := by
      intro c k
      induction c using MvPolynomial.induction_on' with
      | monomial m a =>
        rw [hψA_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            MvPolynomial.coeff_monomial]
        by_cases hmk : m = Finsupp.single 0 k
        · have hm0 : m 0 = k := by rw [hmk]; simp
          have h_eq_pow : i * k = i * (m 0) := by rw [hm0]
          rw [if_pos h_eq_pow, if_pos hmk, mul_one]
        · rw [if_neg hmk]
          have h_neq_pow : ¬ i * k = i * (m 0) := by
            intro hmul
            apply hmk
            have hm0 : m 0 = k := (Nat.eq_of_mul_eq_mul_left hi hmul).symm
            rw [hsingle m, hm0]
          rw [if_neg h_neq_pow, mul_zero]
      | add c1 c2 hc1 hc2 =>
        rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hc1, hc2]
    -- Step 3: For c ∈ A and M ∈ ℕ not divisible by i, the coefficient of ψ_A(c) at M is 0.
    have hψA_coeff_zero : ∀ (c : MvPolynomial (Fin 1) R) (M : ℕ), ¬ i ∣ M →
        Polynomial.coeff (ψ_A c) M = 0 := by
      intro c M hM
      induction c using MvPolynomial.induction_on' with
      | monomial m a =>
        rw [hψA_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have : ¬ M = i * (m 0) := fun heq => hM ⟨m 0, heq⟩
        rw [if_neg this, mul_zero]
      | add c1 c2 hc1 hc2 =>
        rw [map_add, Polynomial.coeff_add, hc1, hc2, add_zero]
    -- Step 4: Compute the coefficient of ψ r at j*a + i*k.
    have hψr_coeff : ∀ (a k : ℕ), a < i →
        Polynomial.coeff (ψ r) (j * a + i * k) =
        MvPolynomial.coeff (Finsupp.single 0 k) (r.coeff a) := by
      intro a k ha
      show Polynomial.coeff (Polynomial.eval₂ ψ_A (Polynomial.X ^ j) r) (j * a + i * k) = _
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single a]
      · -- Term at n = a
        rw [← pow_mul, Polynomial.coeff_mul_X_pow', if_pos (by omega)]
        rw [show j * a + i * k - j * a = i * k from by omega]
        exact hψA_coeff (r.coeff a) k
      · -- Other terms (n ≠ a): contribution is 0.
        intro n hn hna
        rw [← pow_mul, Polynomial.coeff_mul_X_pow']
        by_cases hjn : j * n ≤ j * a + i * k
        · rw [if_pos hjn]
          by_cases hn_lt : n < i
          · -- n < i, n ≠ a: the coefficient index is not divisible by i.
            apply hψA_coeff_zero
            intro hdvd
            -- We work with both n ≤ a and a ≤ n cases via |a - n|
            -- hdvd: i ∣ (j*a + i*k - j*n)
            -- Equivalent: i ∣ (j*a - j*n) (mod i).
            by_cases hna_le : n ≤ a
            · have h_diff : j * a + i * k - j * n = (j * a - j * n) + i * k := by
                have : j * n ≤ j * a := Nat.mul_le_mul_left j hna_le
                omega
              rw [h_diff] at hdvd
              have h2 : i ∣ (j * a - j * n) := by
                have ha_eq : (j * a - j * n) + i * k - i * k = j * a - j * n := by omega
                have := Nat.dvd_sub hdvd ⟨k, rfl⟩
                rwa [ha_eq] at this
              have h3 : i ∣ j * (a - n) := by
                rw [Nat.mul_sub]; exact h2
              have h4 : i ∣ (a - n) :=
                Nat.Coprime.dvd_of_dvd_mul_left h h3
              have h6 : a - n = 0 := Nat.eq_zero_of_dvd_of_lt h4 (by omega)
              have h7 : a ≤ n := Nat.le_of_sub_eq_zero h6
              exact hna (le_antisymm h7 hna_le).symm
            · push_neg at hna_le
              -- n > a, so j*a < j*n ≤ j*a + i*k.
              have hjn_gt : j * a < j * n := (Nat.mul_lt_mul_left hj).mpr hna_le
              -- j*a + i*k - j*n = i*k - (j*n - j*a) (when j*n - j*a ≤ i*k)
              have hjn_diff : j * n - j * a ≤ i * k := by omega
              have h_diff : j * a + i * k - j * n = i * k - (j * n - j * a) := by omega
              rw [h_diff] at hdvd
              -- i ∣ i*k - (j*n - j*a) = i*k - j*(n-a)
              have h2 : i ∣ (j * (n - a)) := by
                have h_sub_eq : j * n - j * a = j * (n - a) := by
                  rw [Nat.mul_sub]
                rw [h_sub_eq] at hdvd
                -- i ∣ (i*k - j*(n-a))
                -- since j*(n-a) ≤ i*k and i ∣ i*k, we get i ∣ j*(n-a)
                have hjn_diff' : j * (n - a) ≤ i * k := by
                  rw [← h_sub_eq]; exact hjn_diff
                have : i ∣ (i * k - (i * k - j * (n - a))) := by
                  exact Nat.dvd_sub ⟨k, rfl⟩ hdvd
                rwa [Nat.sub_sub_self hjn_diff'] at this
              have h4 : i ∣ (n - a) :=
                Nat.Coprime.dvd_of_dvd_mul_left h h2
              have h6 : n - a = 0 := Nat.eq_zero_of_dvd_of_lt h4 (by omega)
              omega
          · -- n ≥ i: r.coeff n = 0
            push_neg at hn_lt
            have : r.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
              (Nat.lt_of_lt_of_le hr_natDeg hn_lt)
            rw [this, map_zero, Polynomial.coeff_zero]
        · rw [if_neg hjn]
      · -- a ∉ Finset.range (r.natDegree + 1) means a > r.natDegree, so r.coeff a = 0
        intro ha_not_in
        rw [Finset.mem_range] at ha_not_in
        push_neg at ha_not_in
        have hra : r.coeff a = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hra, map_zero, zero_mul, Polynomial.coeff_zero]
    -- Step 5: Conclude r = 0.
    have hr_zero : r = 0 := by
      apply Polynomial.ext
      intro a
      rw [Polynomial.coeff_zero]
      by_cases ha : a < i
      · apply MvPolynomial.ext
        intro m
        rw [MvPolynomial.coeff_zero, hsingle m, ← hψr_coeff a (m 0) ha]
        rw [hψ_r, Polynomial.coeff_zero]
      · push_neg at ha
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_of_lt_of_le hr_natDeg ha)
    -- Hence E p = g * q.
    have hEp_eq : E p = g * q := by rw [hEp_decomp, hr_zero, zero_add]
    have hg_div : g ∣ E p := ⟨q, hEp_eq⟩
    -- Pull back: (X 0^i - X 1^j) ∣ p.
    rw [Ideal.mem_span_singleton]
    obtain ⟨q', hq'⟩ := hg_div
    refine ⟨E.symm q', ?_⟩
    apply E.injective
    rw [map_mul, hE_gen, AlgEquiv.apply_symm_apply]
    exact hq'
  · -- Easy direction: span ⊆ ker.
    rw [span_le, Set.singleton_subset_iff]
    show ((X 0)^i - (X 1)^j : MvPolynomial (Fin 2) R) ∈ RingHom.ker φ
    rw [RingHom.mem_ker]
    exact hφ_gen
