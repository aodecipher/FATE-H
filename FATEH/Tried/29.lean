import Mathlib

open IntermediateField Polynomial

/--
Show that if $F$ has characteristic $p$, then all degree $p$ Galois extension of $F$ is to
adjoin a zero of $x^p-x-a$ for some $a \in F$.
-/
theorem exists_nonempty_adjoin_root_X_pow_p_sub_X_sub_C
    {F E : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] [Field E]
    [Algebra F E] [IsGalois F E] (h_deg : Module.finrank F E = p) :
    ∃ a : F, Nonempty (AdjoinRoot (X ^ p - X - C a : F[X]) ≃+* E) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_one_lt : 1 < p := hp_prime.one_lt
  -- E is finite-dimensional over F
  haveI hfin : FiniteDimensional F E := by
    apply Module.finite_of_finrank_pos (R := F) (M := E)
    rw [h_deg]; exact hp_pos
  haveI hsep : Algebra.IsSeparable F E := IsGalois.to_isSeparable
  haveI hCharE : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  -- |Gal(E/F)| = p
  have hcardG : Nat.card (E ≃ₐ[F] E) = p := by
    rw [IsGalois.card_aut_eq_finrank, h_deg]
  haveI : Finite (E ≃ₐ[F] E) := Nat.finite_of_card_ne_zero (by rw [hcardG]; exact hp_pos.ne')
  haveI : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  haveI hcyclic : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_prime_card hcardG
  -- Pick a generator σ of Gal(E/F)
  haveI hntE : Nontrivial (E ≃ₐ[F] E) := by
    have h1 : 1 < Nat.card (E ≃ₐ[F] E) := by rw [hcardG]; exact hp_one_lt
    exact Finite.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨σ, hσne⟩ : ∃ σ : E ≃ₐ[F] E, σ ≠ 1 := exists_ne 1
  have hσtop : Subgroup.zpowers σ = ⊤ := zpowers_eq_top_of_prime_card hcardG hσne
  have hσord : orderOf σ = p := by
    rw [orderOf_eq_card_of_zpowers_eq_top hσtop, hcardG]
  have hσp : σ ^ p = 1 := by rw [← hσord]; exact pow_orderOf_eq_one σ
  have hσpc_app : ∀ x : E, (σ ^ p) x = x := by
    intro x; rw [hσp]; rfl
  -- The set {σ^i | 0 ≤ i < p} is in bijection with Gal(E/F)
  have hpow_inj : Set.InjOn (fun i : ℕ => σ ^ i) (Set.Iio p) := by
    have := pow_injOn_Iio_orderOf (x := σ); rw [hσord] at this; exact this
  have hcardFin : Fintype.card (E ≃ₐ[F] E) = p := by
    rw [← Nat.card_eq_fintype_card]; exact hcardG
  have hinjFin : Function.Injective (fun i : Fin p => σ ^ (i : ℕ)) := by
    intros i j hij
    apply Fin.ext
    exact hpow_inj i.isLt j.isLt hij
  have hbij : Function.Bijective (fun i : Fin p => σ ^ (i : ℕ)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinjFin, ?_⟩
    rw [Fintype.card_fin, hcardFin]
  let e : Fin p ≃ (E ≃ₐ[F] E) := Equiv.ofBijective _ hbij
  -- Sum of σ^i c over i ∈ range p = sum over τ ∈ Gal(E/F) = algebraMap (trace c)
  have hsum_eq_trace : ∀ x : E, ∑ i ∈ Finset.range p, (σ ^ i) x
      = algebraMap F E (Algebra.trace F E x) := by
    intro x
    rw [trace_eq_sum_automorphisms x]
    -- Convert range p to Fin p, then use bijection to Gal(E/F)
    rw [← Fin.sum_univ_eq_sum_range (fun i => (σ ^ i) x) p]
    convert Fintype.sum_equiv e (fun i => (σ ^ (i : ℕ)) x) (fun τ => τ x)
      (fun i => by simp [e])
  -- Find c ∈ E with trace(c) = -1
  obtain ⟨c, hc⟩ : ∃ c : E, Algebra.trace F E c = -1 := Algebra.trace_surjective F E (-1)
  have hsum_c : ∑ i ∈ Finset.range p, (σ ^ i) c = -1 := by
    rw [hsum_eq_trace c, hc, map_neg, map_one]
  -- p • x = 0 in E
  have hpsmul : ∀ x : E, (p : ℕ) • x = 0 := by
    intro x
    rw [← Nat.cast_smul_eq_nsmul (R := E)]
    simp
  -- Define α := ∑ i ∈ range p, (i : ℕ) • (σ^i) c
  set α : E := ∑ i ∈ Finset.range p, (i : ℕ) • (σ ^ i) c with hα_def
  -- Subclaim: σ α = α + 1
  have hσα : σ α = α + 1 := by
    -- σ α = ∑ i ∈ range p, i • (σ^(i+1)) c
    have hσα_eq : σ α = ∑ i ∈ Finset.range p, (i : ℕ) • (σ ^ (i + 1)) c := by
      rw [hα_def, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_nsmul]
      congr 1
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [hσα_eq]
    -- Use the equivalence: range p as a Finset can also be parametrized by shift mod p
    -- We use the bijection φ : Fin p ≃ Fin p, φ i = (i + p - 1) mod p which corresponds to "j = i + 1"
    -- So ∑ i • σ^(i+1) c = ∑ i (where new var j = i+1 for i ≠ p-1, and j = 0 for i = p-1)
    -- Concretely: σ^(i+1) c when i = p-1 is σ^p c = c, and otherwise σ^(i+1) c is just shifted.
    -- We use direct manipulation with Finset.sum_range_succ_comm:
    -- ∑ i ∈ range p, i • σ^(i+1) c = (p-1) • c + ∑ i ∈ range (p-1), i • σ^(i+1) c
    have hsplit_lhs :
        ∑ i ∈ Finset.range p, (i : ℕ) • (σ ^ (i + 1)) c
          = (p - 1) • c + ∑ i ∈ Finset.range (p - 1), (i : ℕ) • (σ ^ (i + 1)) c := by
      have heq : p = (p - 1) + 1 := by omega
      conv_lhs => rw [heq, Finset.sum_range_succ]
      have hpm1 : p - 1 + 1 = p := by omega
      rw [hpm1, hσpc_app c]
      ring
    rw [hsplit_lhs]
    -- α = 0 + ∑ i ∈ range (p-1), (i+1) • σ^(i+1) c (split α via range_succ from i=0)
    -- But we want to compare LHS with α + 1.
    -- α = ∑ i ∈ range p, i • σ^i c
    --   = 0 + ∑ i ∈ Ico 1 p, i • σ^i c   (split off i = 0)
    -- Reindex j = i - 1: ∑ j ∈ range (p-1), (j+1) • σ^(j+1) c
    have hα_eq : α = ∑ j ∈ Finset.range (p - 1), ((j + 1) : ℕ) • (σ ^ (j + 1)) c := by
      rw [hα_def]
      have heq2 : p = 1 + (p - 1) := by omega
      conv_lhs => rw [heq2, Finset.sum_range_add]
      rw [Finset.sum_range_one]
      simp only [zero_smul, zero_add, pow_zero, AlgEquiv.one_apply, add_comm 1]
    rw [hα_eq]
    -- Now: (p-1) • c + ∑ j ∈ range (p-1), j • σ^(j+1) c = ∑ j ∈ range (p-1), (j+1) • σ^(j+1) c + 1
    -- Difference: (p-1)•c - ∑ σ^(j+1) c = 1, i.e., ∑ σ^(j+1) c = (p-1)•c - 1 = -c - 1
    -- We have ∑ j ∈ range p, σ^j c = -1, so ∑ j ∈ Ico 1 p, σ^j c = -1 - c
    -- Note ∑ j ∈ range (p-1), σ^(j+1) c = ∑ k ∈ Ico 1 p, σ^k c (k = j+1) = -1 - c
    have hpsmul_c : ((p - 1 : ℕ) • c) + c = 0 := by
      have heq : (p : ℕ) = (p - 1) + 1 := by omega
      have hpc := hpsmul c
      nth_rewrite 1 [heq] at hpc
      rw [add_nsmul, one_nsmul] at hpc
      exact hpc
    -- Sum of σ^(j+1) c over j ∈ range (p-1)
    have hsum_shift : ∑ j ∈ Finset.range (p - 1), (σ ^ (j + 1)) c = -1 - c := by
      have hsplit : ∑ j ∈ Finset.range p, (σ ^ j) c
          = c + ∑ j ∈ Finset.range (p - 1), (σ ^ (j + 1)) c := by
        have heq : p = 1 + (p - 1) := by omega
        conv_lhs => rw [heq, Finset.sum_range_add]
        rw [Finset.sum_range_one]
        simp only [pow_zero, AlgEquiv.one_apply, add_comm 1]
      rw [hsum_c] at hsplit
      linear_combination -hsplit
    -- Now combine: (j+1) • σ^(j+1) c = j • σ^(j+1) c + σ^(j+1) c
    have hsum_split2 : ∑ j ∈ Finset.range (p - 1), ((j + 1) : ℕ) • (σ ^ (j + 1)) c
        = (∑ j ∈ Finset.range (p - 1), (j : ℕ) • (σ ^ (j + 1)) c)
          + ∑ j ∈ Finset.range (p - 1), (σ ^ (j + 1)) c := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros j _
      rw [add_nsmul, one_nsmul]
    rw [hsum_split2, hsum_shift]
    -- Goal: (p-1) • c + sum_2 = (sum_2 + (-1 - c)) + 1
    -- Equivalently: (p-1) • c + c = 0, which is hpsmul_c
    linear_combination hpsmul_c
  -- α^p - α is fixed by σ
  have hα_fixed : σ (α ^ p - α) = α ^ p - α := by
    rw [map_sub, map_pow, hσα, add_pow_char]
    ring
  -- α^p - α is fixed by all of Gal(E/F)
  have hα_fixed_all : ∀ τ : E ≃ₐ[F] E, τ (α ^ p - α) = α ^ p - α := by
    intro τ
    have hτ : τ ∈ Subgroup.zpowers σ := by rw [hσtop]; exact Subgroup.mem_top _
    -- Show by induction on natural powers, then on integer powers
    have hpow : ∀ n : ℕ, (σ ^ n) (α ^ p - α) = α ^ p - α := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hα_fixed]
    obtain ⟨n, hn⟩ := hτ
    -- hn : (fun x => σ ^ x) n = τ; reduce
    cases n with
    | ofNat n =>
      have hτeq : σ ^ n = τ := by exact_mod_cast hn
      rw [← hτeq]; exact hpow n
    | negSucc n =>
      have hτeq : σ ^ (Int.negSucc n) = τ := hn
      rw [zpow_negSucc] at hτeq
      rw [← hτeq]
      -- Goal: (σ^(n+1))⁻¹ (α^p - α) = α^p - α
      -- σ^(n+1) is an AlgEquiv; σ^(n+1) fixes α^p - α, so its inverse does too
      have hpw := hpow (n + 1)
      apply (σ ^ (n + 1)).injective
      have hcancel : (σ ^ (n + 1)) ((σ ^ (n + 1))⁻¹ (α ^ p - α)) = α ^ p - α := by
        change ((σ ^ (n + 1)) * (σ ^ (n + 1))⁻¹) (α ^ p - α) = α ^ p - α
        rw [mul_inv_cancel]
        rfl
      rw [hcancel, hpw]
  -- α^p - α ∈ range (algebraMap F E)
  have hα_inrange : α ^ p - α ∈ Set.range (algebraMap F E) := by
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    exact hα_fixed_all
  obtain ⟨a, ha⟩ := hα_inrange
  -- α is a root of X^p - X - C a
  have h_root : aeval α (X ^ p - X - C a : F[X]) = 0 := by
    simp [ha]
  -- α ∉ F
  have hα_not_in_F : α ∉ (⊥ : IntermediateField F E) := by
    intro h_in
    rw [IsGalois.mem_bot_iff_fixed] at h_in
    have hσfix := h_in σ
    rw [hσα] at hσfix
    -- hσfix : α + 1 = α
    have h1eq : (1 : E) = 0 := by
      have := add_left_cancel (a := α) (b := 1) (c := 0) (by simp [hσfix])
      exact this
    exact one_ne_zero h1eq
  -- α is integral over F (E is finite)
  have hint : IsIntegral F α := IsIntegral.of_finite F α
  -- F⟮α⟯ = ⊤
  have hadj_top : F⟮α⟯ = ⊤ := by
    have hfin_div : Module.finrank F F⟮α⟯ ∣ Module.finrank F E := by
      have htower := Module.finrank_mul_finrank F F⟮α⟯ E
      exact ⟨Module.finrank F⟮α⟯ E, htower.symm⟩
    rw [h_deg] at hfin_div
    have hfr_eq : Module.finrank F F⟮α⟯ = p := by
      rcases (Nat.dvd_prime hp_prime).mp hfin_div with h1 | hp_eq
      · -- finrank = 1 ⇒ F⟮α⟯ = ⊥ ⇒ α ∈ F, contradiction
        exfalso
        apply hα_not_in_F
        have hadj_bot : F⟮α⟯ = ⊥ := by
          symm
          apply IntermediateField.eq_of_le_of_finrank_le bot_le
          rw [IntermediateField.finrank_bot, h1]
        rw [← hadj_bot]
        exact IntermediateField.mem_adjoin_simple_self F α
      · exact hp_eq
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [hfr_eq, IntermediateField.finrank_top', h_deg]
  -- minpoly degree = p
  have h_minpoly_deg : (minpoly F α).natDegree = p := by
    rw [← IntermediateField.adjoin.finrank hint]
    rw [hadj_top, IntermediateField.finrank_top', h_deg]
  -- Properties of X^p - X - C a
  have hrw_poly : (X ^ p - X - C a : F[X]) = X ^ p + (-X + -C a) := by ring
  have hdeg_tail : (-X + -C a : F[X]).degree < (p : ℕ) := by
    apply lt_of_le_of_lt (degree_add_le _ _)
    rw [degree_neg, degree_neg]
    have hX : (X : F[X]).degree ≤ 1 := degree_X_le
    have hCa : (C a : F[X]).degree ≤ 0 := degree_C_le
    have hmx : max (X : F[X]).degree (C a : F[X]).degree ≤ 1 :=
      max_le hX (le_trans hCa (by norm_num : (0 : WithBot ℕ) ≤ 1))
    apply lt_of_le_of_lt hmx
    exact_mod_cast hp_one_lt
  have h_monic : (X ^ p - X - C a : F[X]).Monic := by
    rw [hrw_poly]
    exact monic_X_pow_add hdeg_tail
  have h_natdeg_target : (X ^ p - X - C a : F[X]).natDegree = p := by
    rw [hrw_poly]
    rw [natDegree_add_eq_left_of_degree_lt]
    · exact natDegree_X_pow p
    · rw [degree_X_pow]; exact hdeg_tail
  have h_minpoly_eq : minpoly F α = X ^ p - X - C a := by
    have h_dvd : minpoly F α ∣ (X ^ p - X - C a : F[X]) :=
      minpoly.dvd F α h_root
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_monic h_dvd
    rw [h_minpoly_deg, h_natdeg_target]
  -- Build the equiv
  refine ⟨a, ⟨?_⟩⟩
  let e1 : AdjoinRoot (X ^ p - X - C a : F[X]) ≃ₐ[F] AdjoinRoot (minpoly F α) :=
    AdjoinRoot.algEquivOfEq F _ _ h_minpoly_eq.symm
  let e2 : AdjoinRoot (minpoly F α) ≃ₐ[F] F⟮α⟯ :=
    IntermediateField.adjoinRootEquivAdjoin F hint
  let e3 : F⟮α⟯ ≃ₐ[F] (⊤ : IntermediateField F E) :=
    IntermediateField.equivOfEq hadj_top
  let e4 : (⊤ : IntermediateField F E) ≃ₐ[F] E := IntermediateField.topEquiv
  exact ((e1.trans e2).trans (e3.trans e4)).toRingEquiv
