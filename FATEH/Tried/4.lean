import Mathlib

/--
Prove that if $p$ is a prime and $P$ is a non-abelian group of order $p^3$, then $|Z(P)| = p$
and $P/Z(P) \cong \mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$.
-/
theorem nonempty_mulEquiv_zMod_prod_zMod {p : ℕ} [Fact p.Prime] {P : Type} [Group P] (hp : Nat.card P = p ^ 3)
    (h : ∃ (a b : P), a * b ≠ b * a) : Nat.card (Subgroup.center P) = p ∧
    Nonempty ((P ⧸ Subgroup.center P) ≃* Multiplicative ((ZMod p) × (ZMod p))) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hpne0 : p ≠ 0 := hp_prime.ne_zero
  have hp_one_lt : 1 < p := hp_prime.one_lt
  haveI : Finite P :=
    Nat.finite_of_card_ne_zero (by rw [hp]; exact pow_ne_zero _ hpne0)
  have hpg : IsPGroup p P := IsPGroup.of_card hp
  obtain ⟨k, hk_pos, hk⟩ := IsPGroup.card_center_eq_prime_pow hp (by norm_num : (0:ℕ) < 3)
  have hk_div : p ^ k ∣ p ^ 3 :=
    hk ▸ hp ▸ Subgroup.card_subgroup_dvd_card _
  have hk_le_3 : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp_one_lt).mp hk_div
  -- Express |P/Z(P)| using card_mul_index
  have hcard_quot : Nat.card (P ⧸ Subgroup.center P) = p ^ (3 - k) := by
    have hmul := (Subgroup.center P).card_mul_index
    rw [Subgroup.index_eq_card] at hmul
    rw [hk, hp] at hmul
    have heq : p ^ k * Nat.card (P ⧸ Subgroup.center P) = p ^ 3 := hmul
    rw [show 3 = k + (3 - k) by omega, pow_add] at heq
    have hpk_pos : 0 < p ^ k := pow_pos (by omega : 0 < p) _
    exact mul_left_cancel₀ hpk_pos.ne' heq
  -- Rule out k = 3
  have hk_ne_3 : k ≠ 3 := by
    intro hk3
    obtain ⟨a, b, hab⟩ := h
    apply hab
    have hcardZ : Nat.card (Subgroup.center P) = Nat.card P := by rw [hk, hp, hk3]
    have hZtop : Subgroup.center P = ⊤ := Subgroup.eq_top_of_card_eq _ hcardZ
    have ha : a ∈ Subgroup.center P := hZtop ▸ Subgroup.mem_top a
    rw [Subgroup.mem_center_iff] at ha
    exact (ha b).symm
  -- Helper: P/Z(P) cyclic ⇒ P abelian
  have hQcyc_abel : IsCyclic (P ⧸ Subgroup.center P) → ∀ a b : P, a * b = b * a := by
    intro hcyc a b
    haveI := hcyc
    exact commutative_of_cyclic_center_quotient
      (QuotientGroup.mk' (Subgroup.center P)) (by rw [QuotientGroup.ker_mk']) a b
  -- Rule out k = 2
  have hk_ne_2 : k ≠ 2 := by
    intro hk2
    obtain ⟨a, b, hab⟩ := h
    apply hab
    have hQcard1 : Nat.card (P ⧸ Subgroup.center P) = p := by
      rw [hcard_quot, hk2]; norm_num
    exact hQcyc_abel (isCyclic_of_prime_card hQcard1) a b
  -- So k = 1
  have hk_eq_1 : k = 1 := by omega
  have hZcard : Nat.card (Subgroup.center P) = p := by
    rw [hk, hk_eq_1, pow_one]
  refine ⟨hZcard, ?_⟩
  -- Now Q = P/Z(P) has order p^2 and is non-cyclic
  have hQcard : Nat.card (P ⧸ Subgroup.center P) = p ^ 2 := by
    rw [hcard_quot, hk_eq_1]
  have hQ_ncyc : ¬ IsCyclic (P ⧸ Subgroup.center P) := by
    intro hcyc
    obtain ⟨a, b, hab⟩ := h
    exact hab (hQcyc_abel hcyc a b)
  -- Q has exponent p
  have hQexp : Monoid.exponent (P ⧸ Subgroup.center P) = p :=
    (not_isCyclic_iff_exponent_eq_prime hp_prime hQcard).mp hQ_ncyc
  -- Construct CommGroup structure on Q
  letI cgQ : CommGroup (P ⧸ Subgroup.center P) :=
    IsPGroup.commGroupOfCardEqPrimeSq hQcard
  -- Switch to additive
  -- Show p • x = 0 for all x : Additive Q
  have hpsmul : ∀ x : Additive (P ⧸ Subgroup.center P), p • x = 0 := by
    have h1 : AddMonoid.exponent (Additive (P ⧸ Subgroup.center P)) ∣ p := by
      rw [AddMonoid.exponent_additive]
      exact dvd_of_eq hQexp
    exact AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp h1
  -- Module (ZMod p) instance
  haveI modZ : Module (ZMod p) (Additive (P ⧸ Subgroup.center P)) :=
    AddCommGroup.zmodModule hpsmul
  -- Cardinality
  have hAcard : Nat.card (Additive (P ⧸ Subgroup.center P)) = p ^ 2 := by
    rw [Nat.card_congr Additive.toMul, hQcard]
  -- Finrank = 2
  have hfinrank : Module.finrank (ZMod p) (Additive (P ⧸ Subgroup.center P)) = 2 := by
    have hpow := FiniteField.pow_finrank_eq_natCard p (Additive (P ⧸ Subgroup.center P))
    rw [hAcard] at hpow
    exact (Nat.pow_right_inj hp_one_lt).mp hpow
  haveI : Finite (Additive (P ⧸ Subgroup.center P)) :=
    Finite.of_equiv _ Additive.ofMul
  haveI : Module.Finite (ZMod p) (Additive (P ⧸ Subgroup.center P)) :=
    @Module.Finite.of_finite (ZMod p) (Additive (P ⧸ Subgroup.center P)) _ _ _ _
  haveI : Module.Free (ZMod p) (Additive (P ⧸ Subgroup.center P)) :=
    Module.Free.of_divisionRing _ _
  -- Build linear equiv
  let b : Module.Basis (Fin 2) (ZMod p) (Additive (P ⧸ Subgroup.center P)) :=
    (Module.finBasis (ZMod p) (Additive (P ⧸ Subgroup.center P))).reindex (finCongr hfinrank)
  let leq : Additive (P ⧸ Subgroup.center P) ≃ₗ[ZMod p] (Fin 2 → ZMod p) := b.equivFun
  let leq2 : (Fin 2 → ZMod p) ≃ₗ[ZMod p] ZMod p × ZMod p := LinearEquiv.finTwoArrow _ _
  let aeq : Additive (P ⧸ Subgroup.center P) ≃+ ZMod p × ZMod p :=
    (leq.trans leq2).toAddEquiv
  exact ⟨AddEquiv.toMultiplicativeRight aeq⟩
