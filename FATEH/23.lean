import Mathlib

/-!
Helper lemmas for proving that a group of order 1053 = 3^4 * 13 is not simple.
-/

namespace NotIsSimpleGroup1053

variable {G : Type} [Group G]

/-- A Sylow 13-subgroup of a group of order 1053 has cardinality 13. -/
private lemma sylow13_card (hG : Nat.card G = 1053) [Finite G] (P : Sylow 13 G) :
    Nat.card (P : Subgroup G) = 13 := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := Sylow.card_eq_multiplicity P
  rw [hG] at h
  have hfact : (Nat.factorization 1053) 13 = 1 := by
    rw [show (1053 : ℕ) = 3^4 * 13 by norm_num]
    rw [Nat.factorization_mul (by norm_num) (by norm_num)]
    rw [Nat.factorization_pow]
    simp [Nat.Prime.factorization (by decide : Nat.Prime 13),
      Nat.Prime.factorization (by decide : Nat.Prime 3)]
  rw [h, hfact, pow_one]

/-- A Sylow 3-subgroup of a group of order 1053 has cardinality 81. -/
private lemma sylow3_card (hG : Nat.card G = 1053) [Finite G] (P : Sylow 3 G) :
    Nat.card (P : Subgroup G) = 81 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := Sylow.card_eq_multiplicity P
  rw [hG] at h
  have hfact : (Nat.factorization 1053) 3 = 4 := by
    rw [show (1053 : ℕ) = 3^4 * 13 by norm_num]
    rw [Nat.factorization_mul (by norm_num) (by norm_num)]
    rw [Nat.factorization_pow]
    simp [Nat.Prime.factorization (by decide : Nat.Prime 13),
      Nat.Prime.factorization (by decide : Nat.Prime 3)]
  rw [h, hfact]; rfl

/-- The number of Sylow 13-subgroups of a group of order 1053 is either 1 or 27. -/
private lemma n13_cases (hG : Nat.card G = 1053) [Finite G] :
    Nat.card (Sylow 13 G) = 1 ∨ Nat.card (Sylow 13 G) = 27 := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨P⟩ : Nonempty (Sylow 13 G) := inferInstance
  have hPcard : Nat.card (P : Subgroup G) = 13 := sylow13_card hG P
  have hPidx : (P : Subgroup G).index = 81 := by
    have := (P : Subgroup G).index_mul_card
    rw [hPcard, hG] at this
    omega
  have hndvd : Nat.card (Sylow 13 G) ∣ 81 := hPidx ▸ P.card_dvd_index
  have hnmod : Nat.card (Sylow 13 G) ≡ 1 [MOD 13] := card_sylow_modEq_one 13 G
  set n := Nat.card (Sylow 13 G)
  have hub : n ≤ 81 := Nat.le_of_dvd (by decide) hndvd
  have hdivs : n = 1 ∨ n = 3 ∨ n = 9 ∨ n = 27 ∨ n = 81 := by
    interval_cases n <;> revert hndvd <;> decide
  rcases hdivs with h | h | h | h | h
  · left; exact h
  · exfalso; rw [h] at hnmod; revert hnmod; decide
  · exfalso; rw [h] at hnmod; revert hnmod; decide
  · right; exact h
  · exfalso; rw [h] at hnmod; revert hnmod; decide

/-- The number of Sylow 3-subgroups of a group of order 1053 is either 1 or 13. -/
private lemma n3_cases (hG : Nat.card G = 1053) [Finite G] :
    Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 13 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
  have hPcard : Nat.card (P : Subgroup G) = 81 := sylow3_card hG P
  have hPidx : (P : Subgroup G).index = 13 := by
    have := (P : Subgroup G).index_mul_card
    rw [hPcard, hG] at this
    omega
  have hndvd : Nat.card (Sylow 3 G) ∣ 13 := hPidx ▸ P.card_dvd_index
  have hnmod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  set n := Nat.card (Sylow 3 G)
  have hub : n ≤ 13 := Nat.le_of_dvd (by decide) hndvd
  have hdivs : n = 1 ∨ n = 13 := by
    interval_cases n <;> revert hndvd <;> decide
  exact hdivs

/-- In a group of order 1053 with n_3 = 13, every Sylow 3-subgroup is self-normalizing. -/
private lemma sylow3_self_normalizing (hG : Nat.card G = 1053) [Finite G]
    (hn3 : Nat.card (Sylow 3 G) = 13) (Q : Sylow 3 G) :
    (Q : Subgroup G).normalizer = (Q : Subgroup G) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hQcard : Nat.card (Q : Subgroup G) = 81 := sylow3_card hG Q
  have hidx : (Q : Subgroup G).normalizer.index = 13 := by
    rw [← Sylow.card_eq_index_normalizer]; exact hn3
  have hncard : Nat.card (Q : Subgroup G).normalizer = 81 := by
    have := (Q : Subgroup G).normalizer.index_mul_card
    rw [hidx, hG] at this
    omega
  have hle : (Q : Subgroup G) ≤ (Q : Subgroup G).normalizer := Subgroup.le_normalizer
  exact (Subgroup.eq_of_le_of_card_ge hle (le_of_eq (hncard.trans hQcard.symm))).symm

/-- Existence of distinct Sylow 3-subgroups with intersection of order 27. -/
private lemma exists_pair_intersection_27 (hG : Nat.card G = 1053) [Finite G]
    (hn3 : Nat.card (Sylow 3 G) = 13) (P3 : Sylow 3 G) :
    ∃ Q : Sylow 3 G, Q ≠ P3 ∧
      Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 27 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hP3card : Nat.card (P3 : Subgroup G) = 81 := sylow3_card hG P3
  have hself : ∀ Q : Sylow 3 G, (Q : Subgroup G).normalizer = (Q : Subgroup G) :=
    fun Q => sylow3_self_normalizing hG hn3 Q
  haveI hfin : Finite (Sylow 3 G) := Nat.finite_of_card_ne_zero (by rw [hn3]; decide)
  haveI : Fintype (Sylow 3 G) := Fintype.ofFinite _
  haveI : Fintype ↥(P3 : Subgroup G) := Fintype.ofFinite _
  haveI : DecidableEq (Sylow 3 G) := Classical.decEq _
  -- For each Q, define stab(Q) := ↑P3 ⊓ ↑Q (its cardinality is the stabilizer cardinality).
  -- By orbit-stabilizer + orbit decomposition: Σ_Q |stab Q| = #orbits * 81.
  -- For Q = P3: |stab P3| = 81. For Q ≠ P3: |stab Q| ∈ {1, 3, 9, 27}.
  -- Hence Σ_{Q ≠ P3} |stab Q| = 81*(#orbits-1), divisible by 81.
  -- Suppose no Q ≠ P3 has |stab Q| = 27. Then |stab Q| ∈ {1, 3, 9}.
  -- Sum is in [12, 108] divisible by 81 → = 81.
  -- With 12 terms in {1, 3, 9} summing to 81: parity contradiction.
  by_contra hno
  push_neg at hno
  -- For each Q ≠ P3: |stab Q| ∈ {1, 3, 9, 27}, and not 27 by assumption, so ∈ {1, 3, 9}.
  have hstab_le : ∀ Q : Sylow 3 G, Q ≠ P3 →
      Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∈
        ({1, 3, 9} : Finset ℕ) := by
    intro Q hQ
    have hQcard : Nat.card (Q : Subgroup G) = 81 := sylow3_card hG Q
    set n := Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) with hn_def
    -- n divides 81 (since it's a subgroup of P3 of order 81)
    have hndvd : n ∣ 81 := by
      have h := Subgroup.card_dvd_of_le (inf_le_left : ((P3 : Subgroup G) ⊓ (Q : Subgroup G)) ≤ (P3 : Subgroup G))
      rw [hP3card] at h
      exact h
    -- n ≠ 81 (else inf = P3, so P3 ≤ Q, so P3 = Q since same order, contradiction)
    have hn_ne_81 : n ≠ 81 := by
      intro h81
      have hP3leQ : (P3 : Subgroup G) ≤ (Q : Subgroup G) := by
        have hcard_eq : Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) =
            Nat.card (P3 : Subgroup G) := h81.trans hP3card.symm
        have hle : ((P3 : Subgroup G) ⊓ (Q : Subgroup G)) ≤ (P3 : Subgroup G) := inf_le_left
        have heq := Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_eq.symm)
        rw [← heq]; exact inf_le_right
      have : (P3 : Subgroup G) = (Q : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge hP3leQ (le_of_eq (hQcard.trans hP3card.symm))
      exact hQ.symm (Sylow.ext this)
    have hn_ne_27 : n ≠ 27 := hno Q hQ
    -- Divisors of 81: 1, 3, 9, 27, 81
    have hdivs : n = 1 ∨ n = 3 ∨ n = 9 ∨ n = 27 ∨ n = 81 := by
      have hub : n ≤ 81 := Nat.le_of_dvd (by decide) hndvd
      have hpos : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')
      interval_cases n <;> revert hndvd <;> decide
    rcases hdivs with h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · exact absurd h hn_ne_27
    · exact absurd h hn_ne_81
  -- Now derive contradiction via parity counting.
  -- Use Burnside-like Σ_Q |stab Q| = 81 × #orbits to get 81 ∣ S
  -- where S := Σ_{Q ≠ P3} |↑P3 ⊓ ↑Q|.
  -- S has 12 terms each odd (∈ {1, 3, 9}), so S is even. But 81 is odd, contradiction.
  haveI hPGr : IsPGroup 3 (P3 : Subgroup G) := P3.isPGroup'
  haveI : DecidableEq (Sylow 3 G) := Classical.decEq _
  -- Express each stabilizer cardinality as |↑P3 ⊓ ↑Q|.
  have hstab_card : ∀ Q : Sylow 3 G,
      Nat.card (MulAction.stabilizer (↥(P3 : Subgroup G)) Q) =
        Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) := by
    intro Q
    have hstab_eq : MulAction.stabilizer (↥(P3 : Subgroup G)) Q =
        ((Q : Subgroup G).normalizer).subgroupOf (P3 : Subgroup G) := by
      ext g
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
      change (g : G) • Q = Q ↔ (g : G) ∈ (Q : Subgroup G).normalizer
      exact Sylow.smul_eq_iff_mem_normalizer
    rw [hstab_eq]
    -- (Q.normalizer).subgroupOf P3 = (P3 ⊓ Q.normalizer).subgroupOf P3.
    have hsubgpOf : ((Q : Subgroup G).normalizer).subgroupOf (P3 : Subgroup G) =
        ((P3 : Subgroup G) ⊓ (Q : Subgroup G).normalizer).subgroupOf (P3 : Subgroup G) := by
      rw [inf_comm, Subgroup.inf_subgroupOf_right]
    rw [hsubgpOf]
    have hle : (P3 : Subgroup G) ⊓ (Q : Subgroup G).normalizer ≤ (P3 : Subgroup G) := inf_le_left
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
        hPGr.inf_normalizer_sylow]
  -- Express stabilizer cardinality of P3 itself as 81.
  have hstab_P3 : Nat.card (MulAction.stabilizer (↥(P3 : Subgroup G)) P3) = 81 := by
    rw [hstab_card]
    rw [show (P3 : Subgroup G) ⊓ (P3 : Subgroup G) = (P3 : Subgroup G) from inf_idem _]
    exact hP3card
  -- Need Fintype instances for Burnside.
  haveI : ∀ Q : Sylow 3 G, Fintype (MulAction.stabilizer (↥(P3 : Subgroup G)) Q) := fun _ =>
    Fintype.ofFinite _
  haveI : ∀ g : ↥(P3 : Subgroup G), Fintype (MulAction.fixedBy (Sylow 3 G) g) := fun _ =>
    Fintype.ofFinite _
  -- Burnside: Σ_g |Fix g| = #orbits × |↥(↑P3)|
  have hburn : ∑ g : ↥(P3 : Subgroup G), Fintype.card (MulAction.fixedBy (Sylow 3 G) g) =
      Fintype.card (MulAction.orbitRel.Quotient (↥(P3 : Subgroup G)) (Sylow 3 G)) *
        Fintype.card (↥(P3 : Subgroup G)) :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group _ _
  -- (Σ g, {Q | g • Q = Q}) ≃ (Σ Q, {g | g • Q = Q}) by swap
  have hsum_eq : ∑ g : ↥(P3 : Subgroup G), Fintype.card (MulAction.fixedBy (Sylow 3 G) g) =
      ∑ Q : Sylow 3 G, Fintype.card (MulAction.stabilizer (↥(P3 : Subgroup G)) Q) := by
    rw [← Fintype.card_sigma, ← Fintype.card_sigma]
    apply Fintype.card_congr
    refine ⟨fun x => ⟨x.2, x.1, x.2.2⟩, fun x => ⟨x.2, x.1, x.2.2⟩, ?_, ?_⟩
    · rintro ⟨g, Q, hQ⟩; rfl
    · rintro ⟨Q, g, hQ⟩; rfl
  -- 81 ∣ Σ_Q |stab Q|
  have hP3card_fin : Fintype.card (↥(P3 : Subgroup G)) = 81 := by
    rw [← Nat.card_eq_fintype_card]; exact hP3card
  have hdvd_sum : 81 ∣ ∑ Q : Sylow 3 G,
      Fintype.card (MulAction.stabilizer (↥(P3 : Subgroup G)) Q) := by
    rw [← hsum_eq, hburn, hP3card_fin, mul_comm]
    exact ⟨_, rfl⟩
  -- Convert Fintype.card to Nat.card.
  have hsum_natcard : ∑ Q : Sylow 3 G,
      Fintype.card (MulAction.stabilizer (↥(P3 : Subgroup G)) Q) =
      ∑ Q : Sylow 3 G, Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) := by
    apply Finset.sum_congr rfl
    intro Q _
    rw [← Nat.card_eq_fintype_card]; exact hstab_card Q
  rw [hsum_natcard] at hdvd_sum
  -- Cardinality of Sylow 3 G as Finset univ.
  have hcard_univ : (Finset.univ : Finset (Sylow 3 G)).card = 13 := by
    rw [show (Finset.univ : Finset (Sylow 3 G)).card = Nat.card (Sylow 3 G) from
      (Nat.card_eq_fintype_card).symm]
    exact hn3
  -- Split sum at Q = P3.
  have hsplit : ∑ Q : Sylow 3 G, Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) =
      81 + ∑ Q ∈ Finset.univ.erase P3,
        Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) := by
    have hsea := Finset.sum_erase_add (Finset.univ : Finset (Sylow 3 G))
      (fun Q : Sylow 3 G => Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G))
      (Finset.mem_univ P3)
    simp only at hsea
    have hPP : Nat.card ((P3 : Subgroup G) ⊓ (P3 : Subgroup G) : Subgroup G) = 81 := by
      rw [inf_idem]; exact hP3card
    rw [hPP] at hsea
    omega
  -- 81 ∣ S where S = sum over Q ≠ P3.
  set S := ∑ Q ∈ (Finset.univ : Finset (Sylow 3 G)).erase P3,
      Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) with hS_def
  have hdvd_S : 81 ∣ S := by
    have h81 : (81 : ℕ) ∣ 81 := dvd_refl _
    have hsubrew : S = (∑ Q : Sylow 3 G, Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G)) - 81 := by
      rw [hsplit]; omega
    rw [hsubrew]
    exact Nat.dvd_sub hdvd_sum h81
  -- Each term in S is odd (1, 3, or 9), so S has parity = card of erase mod 2 = 12 mod 2 = 0.
  -- But 81 mod 2 = 1, so 81 ∤ S unless S ≥ 162. Show S ≤ 108 < 162. Contradiction.
  have herase_card : ((Finset.univ : Finset (Sylow 3 G)).erase P3).card = 12 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]
  -- Each term ≤ 9.
  have hterm_le : ∀ Q ∈ ((Finset.univ : Finset (Sylow 3 G)).erase P3),
      Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ≤ 9 := by
    intro Q hQ
    have hQne : Q ≠ P3 := Finset.ne_of_mem_erase hQ
    have hmem : Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∈
        ({1, 3, 9} : Finset ℕ) := hstab_le Q hQne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have hS_le : S ≤ 108 := by
    have hsumle := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, herase_card, smul_eq_mul] at hsumle
    omega
  -- S is even: each term is odd, and there are 12 (even) terms.
  -- We compute S mod 2 = (12 * 1) mod 2 = 0.
  have hmod_each : ∀ Q ∈ ((Finset.univ : Finset (Sylow 3 G)).erase P3),
      Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) % 2 = 1 := by
    intro Q hQ
    have hQne : Q ≠ P3 := Finset.ne_of_mem_erase hQ
    have hmem : Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∈
        ({1, 3, 9} : Finset ℕ) := hstab_le Q hQne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> rw [h]
  have hS_mod : S % 2 = 0 := by
    rw [hS_def, Finset.sum_nat_mod]
    have hcong : ∑ Q ∈ ((Finset.univ : Finset (Sylow 3 G)).erase P3),
        Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) % 2 =
        ∑ _ ∈ ((Finset.univ : Finset (Sylow 3 G)).erase P3), 1 :=
      Finset.sum_congr rfl hmod_each
    rw [hcong, Finset.sum_const, herase_card, smul_eq_mul]
  -- 81 ∣ S, S ≤ 108, S even. Possible S ∈ {0, 81}. S even rules out 81 (odd). So S = 0.
  -- But each term ≥ 1 and there are 12 terms, so S ≥ 12. Contradiction.
  obtain ⟨k, hk⟩ := hdvd_S
  have hk_le : k ≤ 1 := by
    by_contra hle; push_neg at hle
    have : S ≥ 162 := by rw [hk]; nlinarith
    omega
  have hS_ge : 12 ≤ S := by
    have hge : ∀ Q ∈ ((Finset.univ : Finset (Sylow 3 G)).erase P3),
        (1 : ℕ) ≤ Nat.card ((P3 : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) :=
      fun Q _ => Nat.card_pos
    have := Finset.sum_le_sum hge
    rw [Finset.sum_const, herase_card, smul_eq_mul] at this
    simpa using this
  interval_cases k
  · omega
  · -- k = 1, S = 81. But S is even, 81 is odd.
    rw [hk] at hS_mod; norm_num at hS_mod

end NotIsSimpleGroup1053

open NotIsSimpleGroup1053 in
/--
Prove that if $\#G = 1053$ then $G$ is not simple.
-/
theorem not_isSimpleGroup_of_card_eq_1053 (G : Type) [Group G]
    [Finite G] (h_card : Nat.card G = 1053) : ¬ IsSimpleGroup G := by
  haveI hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI hp13 : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro hsimple
  obtain ⟨P13⟩ : Nonempty (Sylow 13 G) := inferInstance
  obtain ⟨P3⟩ : Nonempty (Sylow 3 G) := inferInstance
  have hP13card : Nat.card (P13 : Subgroup G) = 13 := sylow13_card h_card P13
  have hP3card : Nat.card (P3 : Subgroup G) = 81 := sylow3_card h_card P3
  -- Case 1: n_13 = 1 ⇒ unique Sylow 13 ⇒ normal Sylow 13 ⇒ contradicts simple
  rcases n13_cases h_card with hn13 | hn13
  · haveI : Subsingleton (Sylow 13 G) :=
      Finite.card_le_one_iff_subsingleton.mp hn13.le
    have hnormal : (P13 : Subgroup G).Normal := P13.normal_of_subsingleton
    rcases hsimple.eq_bot_or_eq_top_of_normal _ hnormal with h | h
    · rw [h, Subgroup.card_bot] at hP13card; exact absurd hP13card (by decide)
    · rw [h, Subgroup.card_top, h_card] at hP13card; exact absurd hP13card (by decide)
  -- Case 2: n_13 = 27. Now consider n_3.
  rcases n3_cases h_card with hn3 | hn3
  · haveI : Subsingleton (Sylow 3 G) :=
      Finite.card_le_one_iff_subsingleton.mp hn3.le
    have hnormal : (P3 : Subgroup G).Normal := P3.normal_of_subsingleton
    rcases hsimple.eq_bot_or_eq_top_of_normal _ hnormal with h | h
    · rw [h, Subgroup.card_bot] at hP3card; exact absurd hP3card (by decide)
    · rw [h, Subgroup.card_top, h_card] at hP3card; exact absurd hP3card (by decide)
  -- Hard case: n_3 = 13 ∧ n_13 = 27.
  -- By exists_pair_intersection_27, find Q ≠ P3 with |↑P3 ⊓ ↑Q| = 27.
  obtain ⟨Q, hQne, hcard27⟩ := exists_pair_intersection_27 h_card hn3 P3
  set H := (P3 : Subgroup G) ⊓ (Q : Subgroup G) with hH_def
  have hQcard : Nat.card (Q : Subgroup G) = 81 := sylow3_card h_card Q
  -- H ≤ P3 and H ≤ Q
  have hHleP3 : H ≤ (P3 : Subgroup G) := inf_le_left
  have hHleQ : H ≤ (Q : Subgroup G) := inf_le_right
  -- Helper: if K is a Sylow 3-subgroup of order 81 and H ≤ K with |H| = 27,
  -- then H has index 3 in K (smallest prime factor of |K|), so H ⊴ K, hence K ≤ N_G(H).
  have key : ∀ K : Subgroup G, Nat.card K = 81 → H ≤ K → K ≤ H.normalizer := by
    intro K hKcard hHleK
    -- Compute index of (H.subgroupOf K) in K.
    have hHKcard : Nat.card (H.subgroupOf K) = 27 := by
      have : Nat.card (H.subgroupOf K) = Nat.card H :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHleK).toEquiv
      rw [this, hcard27]
    have hidx : (H.subgroupOf K).index = 3 := by
      have h := (H.subgroupOf K).index_mul_card
      rw [hHKcard, hKcard] at h
      omega
    have hminFac : (Nat.card K).minFac = 3 := by
      rw [hKcard]; native_decide
    haveI : (H.subgroupOf K).Normal :=
      Subgroup.normal_of_index_eq_minFac_card (hidx.trans hminFac.symm)
    exact Subgroup.le_normalizer_of_normal_subgroupOf hHleK
  have hP3subN : (P3 : Subgroup G) ≤ H.normalizer := key (P3 : Subgroup G) hP3card hHleP3
  have hQsubN : (Q : Subgroup G) ≤ H.normalizer := key (Q : Subgroup G) hQcard hHleQ
  -- N_G(H) ⊇ P3 of order 81, divides 1053. Multiples of 81 in {1,3,9,13,27,39,81,117,351,1053}: {81, 1053}.
  -- N_G(H) ⊇ Q with Q ≠ P3, so N_G(H) ⊋ P3, hence > 81. So = 1053.
  -- So H ⊴ G, and |H| = 27, contradicts simple.
  have hP3card_dvd_N : 81 ∣ Nat.card H.normalizer := by
    have := Subgroup.card_dvd_of_le hP3subN
    rw [hP3card] at this; exact this
  have hN_dvd_G : Nat.card H.normalizer ∣ 1053 := by
    rw [← h_card]; exact Subgroup.card_subgroup_dvd_card _
  have hN_ne_81 : Nat.card H.normalizer ≠ 81 := by
    intro h81
    -- |N| = 81 = |P3| with P3 ≤ N gives N = P3.
    have hN_eq_P3 : (P3 : Subgroup G) = H.normalizer :=
      Subgroup.eq_of_le_of_card_ge hP3subN (le_of_eq (h81.trans hP3card.symm))
    -- Then Q ≤ N = P3, so Q = P3 by cardinality.
    have hQleP3 : (Q : Subgroup G) ≤ (P3 : Subgroup G) := hN_eq_P3 ▸ hQsubN
    have hPQ : (Q : Subgroup G) = (P3 : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hQleP3 (le_of_eq (hP3card.trans hQcard.symm))
    exact hQne (Sylow.ext hPQ)
  -- Multiples of 81 dividing 1053: only 81, 1053. So |N| = 1053.
  have hN_card : Nat.card H.normalizer = 1053 := by
    have hub : Nat.card H.normalizer ≤ 1053 := Nat.le_of_dvd (by decide) hN_dvd_G
    have hdivs : Nat.card H.normalizer = 81 ∨ Nat.card H.normalizer = 1053 := by
      have h81dvd := hP3card_dvd_N
      have hdvdG := hN_dvd_G
      set m := Nat.card H.normalizer with hmdef
      interval_cases m <;> revert h81dvd hdvdG <;> decide
    rcases hdivs with h | h
    · exact absurd h hN_ne_81
    · exact h
  -- N_G(H) = ⊤
  have hN_top : H.normalizer = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [hN_card, ← h_card]
  -- H ⊴ G
  have hH_normal : H.Normal := Subgroup.normalizer_eq_top_iff.mp hN_top
  -- Contradicts simple
  rcases hsimple.eq_bot_or_eq_top_of_normal _ hH_normal with h | h
  · rw [h, Subgroup.card_bot] at hcard27
    exact absurd hcard27 (by decide)
  · rw [h, Subgroup.card_top, h_card] at hcard27
    exact absurd hcard27 (by decide)
