import Mathlib

/-!
Helper lemmas for proving that a group of order 3393 = 3² × 13 × 29 is not simple.
-/

namespace NotIsSimpleGroup3393

variable {G : Type} [Group G]

/-- A Sylow 29-subgroup of a group of order 3393 has cardinality 29. -/
private lemma sylow29_card (hG : Nat.card G = 3393) [Finite G] (P : Sylow 29 G) :
    Nat.card (P : Subgroup G) = 29 := by
  haveI : Fact (Nat.Prime 29) := ⟨by decide⟩
  have h := Sylow.card_eq_multiplicity P
  rw [hG] at h
  have hfact : (Nat.factorization 3393) 29 = 1 := by
    rw [show (3393 : ℕ) = 3 ^ 2 * 13 * 29 by norm_num]
    rw [Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_pow]
    simp [Nat.Prime.factorization (by decide : Nat.Prime 29),
      Nat.Prime.factorization (by decide : Nat.Prime 13),
      Nat.Prime.factorization (by decide : Nat.Prime 3)]
  rw [h, hfact, pow_one]

/-- A Sylow 13-subgroup of a group of order 3393 has cardinality 13. -/
private lemma sylow13_card (hG : Nat.card G = 3393) [Finite G] (P : Sylow 13 G) :
    Nat.card (P : Subgroup G) = 13 := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := Sylow.card_eq_multiplicity P
  rw [hG] at h
  have hfact : (Nat.factorization 3393) 13 = 1 := by
    rw [show (3393 : ℕ) = 3 ^ 2 * 13 * 29 by norm_num]
    rw [Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_pow]
    simp [Nat.Prime.factorization (by decide : Nat.Prime 29),
      Nat.Prime.factorization (by decide : Nat.Prime 13),
      Nat.Prime.factorization (by decide : Nat.Prime 3)]
  rw [h, hfact, pow_one]

/-- The number of Sylow 29-subgroups of a group of order 3393 is either 1 or 117. -/
private lemma n29_cases (hG : Nat.card G = 3393) [Finite G] :
    Nat.card (Sylow 29 G) = 1 ∨ Nat.card (Sylow 29 G) = 117 := by
  haveI : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨P⟩ : Nonempty (Sylow 29 G) := inferInstance
  have hPcard : Nat.card (P : Subgroup G) = 29 := sylow29_card hG P
  have hPidx : (P : Subgroup G).index = 117 := by
    have := (P : Subgroup G).index_mul_card
    rw [hPcard, hG] at this
    omega
  have hndvd : Nat.card (Sylow 29 G) ∣ 117 := hPidx ▸ P.card_dvd_index
  have hnmod : Nat.card (Sylow 29 G) ≡ 1 [MOD 29] := card_sylow_modEq_one 29 G
  set n := Nat.card (Sylow 29 G)
  have hub : n ≤ 117 := Nat.le_of_dvd (by decide) hndvd
  -- divisors of 117 = 3^2 * 13: 1, 3, 9, 13, 39, 117
  have hdivs : n = 1 ∨ n = 3 ∨ n = 9 ∨ n = 13 ∨ n = 39 ∨ n = 117 := by
    interval_cases n <;> revert hndvd <;> decide
  rcases hdivs with h | h | h | h | h | h
  · left; exact h
  · exfalso; rw [h] at hnmod; revert hnmod; decide
  · exfalso; rw [h] at hnmod; revert hnmod; decide
  · exfalso; rw [h] at hnmod; revert hnmod; decide
  · exfalso; rw [h] at hnmod; revert hnmod; decide
  · right; exact h

/-- The number of Sylow 13-subgroups of a group of order 3393 is either 1 or 261. -/
private lemma n13_cases (hG : Nat.card G = 3393) [Finite G] :
    Nat.card (Sylow 13 G) = 1 ∨ Nat.card (Sylow 13 G) = 261 := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨P⟩ : Nonempty (Sylow 13 G) := inferInstance
  have hPcard : Nat.card (P : Subgroup G) = 13 := sylow13_card hG P
  have hPidx : (P : Subgroup G).index = 261 := by
    have := (P : Subgroup G).index_mul_card
    rw [hPcard, hG] at this
    omega
  have hndvd : Nat.card (Sylow 13 G) ∣ 261 := hPidx ▸ P.card_dvd_index
  have hnmod : Nat.card (Sylow 13 G) ≡ 1 [MOD 13] := card_sylow_modEq_one 13 G
  set n := Nat.card (Sylow 13 G)
  have hub : n ≤ 261 := Nat.le_of_dvd (by decide) hndvd
  -- divisors of 261 = 3^2 * 29: 1, 3, 9, 29, 87, 261
  have hdivs : n = 1 ∨ n = 3 ∨ n = 9 ∨ n = 29 ∨ n = 87 ∨ n = 261 := by
    interval_cases n <;> revert hndvd <;> decide
  rcases hdivs with h | h | h | h | h | h
  · left; exact h
  · exfalso; rw [h] at hnmod; revert hnmod; decide
  · exfalso; rw [h] at hnmod; revert hnmod; decide
  · exfalso; rw [h] at hnmod; revert hnmod; decide
  · exfalso; rw [h] at hnmod; revert hnmod; decide
  · right; exact h

/-- Each non-identity element of a Sylow `p`-subgroup of cardinality `p` has order `p`. -/
private lemma orderOf_eq_p_of_mem_sylow_card_p [Finite G]
    (p : ℕ) [Fact (Nat.Prime p)] (P : Sylow p G) (hP : Nat.card (P : Subgroup G) = p)
    {x : G} (hx : x ∈ (P : Subgroup G)) (hx1 : x ≠ 1) : orderOf x = p := by
  have hp_prime : Nat.Prime p := Fact.out
  let y : (P : Subgroup G) := ⟨x, hx⟩
  have hy_ne : y ≠ 1 := fun h => hx1 (by simpa [y] using congrArg Subtype.val h)
  have horder_eq : orderOf (y : G) = orderOf y := Subgroup.orderOf_coe y
  have hdvd : orderOf y ∣ p := by
    have := orderOf_dvd_natCard y
    rw [hP] at this; exact this
  rcases (Nat.dvd_prime hp_prime).mp hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hy_ne
  · rw [← horder_eq] at h; exact h

/-- Distinct Sylow `p`-subgroups of cardinality `p` intersect trivially. -/
private lemma sylow_p_disjoint [Finite G] (p : ℕ) [Fact (Nat.Prime p)]
    (hsp : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p)
    {P Q : Sylow p G} (hPQ : P ≠ Q) :
    Disjoint (P : Subgroup G) (Q : Subgroup G) := by
  rw [Subgroup.disjoint_def]
  intro x hxP hxQ
  by_contra hx1
  have hPcard : Nat.card (P : Subgroup G) = p := hsp P
  have hQcard : Nat.card (Q : Subgroup G) = p := hsp Q
  have hordP : orderOf x = p := orderOf_eq_p_of_mem_sylow_card_p p P hPcard hxP hx1
  have hzpowP : Subgroup.zpowers x ≤ (P : Subgroup G) := by
    rw [Subgroup.zpowers_le]; exact hxP
  have hzpowQ : Subgroup.zpowers x ≤ (Q : Subgroup G) := by
    rw [Subgroup.zpowers_le]; exact hxQ
  have hzcard : Nat.card (Subgroup.zpowers x) = p := by
    rw [Nat.card_zpowers, hordP]
  have hzeqP : Subgroup.zpowers x = (P : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge hzpowP
    rw [hzcard, hPcard]
  have hzeqQ : Subgroup.zpowers x = (Q : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge hzpowQ
    rw [hzcard, hQcard]
  apply hPQ
  apply Sylow.ext
  rw [← hzeqP, hzeqQ]

/-- The set of order-`p` elements equals the disjoint union of `P \ {1}` over Sylow `p`-subgroups. -/
private lemma orderOf_eq_p_eq_biUnion [Finite G] (p : ℕ) [Fact (Nat.Prime p)]
    (hsp : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p) :
    {x : G | orderOf x = p} = ⋃ P : Sylow p G, ((P : Subgroup G) : Set G) \ {1} := by
  have hp_prime : Nat.Prime p := Fact.out
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_diff, Set.mem_singleton_iff,
    SetLike.mem_coe]
  constructor
  · intro hord
    have hx_ne : x ≠ 1 := by
      intro h; rw [h, orderOf_one] at hord
      exact absurd hord (fun h' => hp_prime.one_lt.ne' h'.symm)
    have hzcard : Nat.card (Subgroup.zpowers x) = p := by
      rw [Nat.card_zpowers, hord]
    have hzpg : IsPGroup p (Subgroup.zpowers x) := by
      rw [IsPGroup.iff_card]
      exact ⟨1, by rw [hzcard, pow_one]⟩
    obtain ⟨P, hP⟩ := IsPGroup.exists_le_sylow hzpg
    refine ⟨P, ?_, hx_ne⟩
    exact hP (Subgroup.mem_zpowers x)
  · rintro ⟨P, hxP, hx_ne⟩
    exact orderOf_eq_p_of_mem_sylow_card_p p P (hsp P) hxP hx_ne

/-- The set of order-`p` elements has cardinality `(n_p) * (p - 1)`. -/
private lemma order_p_count [Finite G] (p : ℕ) [Fact (Nat.Prime p)]
    (hsp : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p) :
    ({x : G | orderOf x = p} : Set G).ncard = Nat.card (Sylow p G) * (p - 1) := by
  haveI : Fintype (Sylow p G) := Fintype.ofFinite _
  rw [orderOf_eq_p_eq_biUnion p hsp]
  rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) ?_]
  · have heach : ∀ P : Sylow p G,
        (((P : Subgroup G) : Set G) \ ({1} : Set G)).ncard = p - 1 := by
      intro P
      have hmem : (1 : G) ∈ ((P : Subgroup G) : Set G) := (P : Subgroup G).one_mem
      rw [Set.ncard_diff_singleton_of_mem hmem]
      have : ((P : Subgroup G) : Set G).ncard = Nat.card ↥(P : Subgroup G) :=
        (Nat.card_coe_set_eq _).symm
      rw [this, hsp P]
    simp_rw [heach]
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul]
  · -- pairwise disjoint
    intro P Q hPQ
    show Disjoint (((P : Subgroup G) : Set G) \ {1}) (((Q : Subgroup G) : Set G) \ {1})
    have hd := sylow_p_disjoint p hsp hPQ
    rw [Subgroup.disjoint_def] at hd
    rw [Set.disjoint_iff]
    rintro x ⟨⟨hxP, hx1⟩, ⟨hxQ, _⟩⟩
    exact hx1 (hd hxP hxQ)

end NotIsSimpleGroup3393

open NotIsSimpleGroup3393 in
/--
Prove that if $\#G = 3393$ then $G$ is not simple.
-/
theorem not_isSimpleGroup_of_card_eq_3393 {G : Type} [Group G] (h : Nat.card G = 3393) :
    ¬ IsSimpleGroup G := by
  haveI hfin : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  haveI hp29 : Fact (Nat.Prime 29) := ⟨by decide⟩
  haveI hp13 : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro hsimple
  obtain ⟨P29⟩ : Nonempty (Sylow 29 G) := inferInstance
  obtain ⟨P13⟩ : Nonempty (Sylow 13 G) := inferInstance
  have hP29card : Nat.card (P29 : Subgroup G) = 29 := sylow29_card h P29
  have hP13card : Nat.card (P13 : Subgroup G) = 13 := sylow13_card h P13
  -- Case 1: n_29 = 1 ⇒ unique Sylow 29 ⇒ normal Sylow 29
  rcases n29_cases h with hn29 | hn29
  · haveI : Subsingleton (Sylow 29 G) :=
      Finite.card_le_one_iff_subsingleton.mp hn29.le
    have hnormal : (P29 : Subgroup G).Normal := P29.normal_of_subsingleton
    rcases hsimple.eq_bot_or_eq_top_of_normal _ hnormal with heq | heq
    · rw [heq, Subgroup.card_bot] at hP29card; exact absurd hP29card (by decide)
    · rw [heq, Subgroup.card_top, h] at hP29card; exact absurd hP29card (by decide)
  -- Case 2: n_29 = 117. Now consider n_13.
  rcases n13_cases h with hn13 | hn13
  · haveI : Subsingleton (Sylow 13 G) :=
      Finite.card_le_one_iff_subsingleton.mp hn13.le
    have hnormal : (P13 : Subgroup G).Normal := P13.normal_of_subsingleton
    rcases hsimple.eq_bot_or_eq_top_of_normal _ hnormal with heq | heq
    · rw [heq, Subgroup.card_bot] at hP13card; exact absurd hP13card (by decide)
    · rw [heq, Subgroup.card_top, h] at hP13card; exact absurd hP13card (by decide)
  -- Case 3: n_29 = 117, n_13 = 261. Element-counting contradiction.
  exfalso
  have h29_count : ({x : G | orderOf x = 29} : Set G).ncard = 117 * 28 := by
    rw [order_p_count 29 (sylow29_card h), hn29]
  have h13_count : ({x : G | orderOf x = 13} : Set G).ncard = 261 * 12 := by
    rw [order_p_count 13 (sylow13_card h), hn13]
  -- Order-29 and order-13 sets are disjoint
  have hdisj : Disjoint ({x : G | orderOf x = 29} : Set G) ({x : G | orderOf x = 13} : Set G) := by
    rw [Set.disjoint_iff]
    rintro x ⟨h29x, h13x⟩
    simp only [Set.mem_setOf_eq] at h29x h13x
    rw [h29x] at h13x
    exact absurd h13x (by decide)
  -- Identity in neither set
  have h1_not29 : (1 : G) ∉ ({x : G | orderOf x = 29} : Set G) := by
    simp only [Set.mem_setOf_eq, orderOf_one]; decide
  have h1_not13 : (1 : G) ∉ ({x : G | orderOf x = 13} : Set G) := by
    simp only [Set.mem_setOf_eq, orderOf_one]; decide
  -- Total |order 29| + |order 13| + 1 = 3276 + 3132 + 1 = 6409 > 3393 = |G|
  have hsize : ({x : G | orderOf x = 29} ∪ {x : G | orderOf x = 13} ∪ {1} : Set G).ncard = 6409 := by
    have hd2 : Disjoint ({x : G | orderOf x = 29} ∪ {x : G | orderOf x = 13} : Set G)
        ({1} : Set G) := by
      rw [Set.disjoint_iff]
      rintro x ⟨hx, hx1⟩
      simp only [Set.mem_singleton_iff] at hx1
      subst hx1
      rcases hx with hx | hx
      · exact h1_not29 hx
      · exact h1_not13 hx
    rw [Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)]
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    rw [h29_count, h13_count, Set.ncard_singleton]
  have hG_card : (Set.univ : Set G).ncard = 3393 := by
    rw [Set.ncard_univ]; exact h
  have hle : 6409 ≤ 3393 := by
    rw [← hsize, ← hG_card]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  exact absurd hle (by decide)
