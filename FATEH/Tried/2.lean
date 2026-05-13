import Mathlib

/-!
Helper lemmas for proving that a group of order 56 is not simple.
-/

namespace NotIsSimpleGroup56

variable {G : Type} [Group G]

/-- A Sylow 7-subgroup of a group of order 56 has cardinality 7. -/
private lemma sylow7_card (hG : Nat.card G = 56) [Finite G] (P : Sylow 7 G) :
    Nat.card (P : Subgroup G) = 7 := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := Sylow.card_eq_multiplicity P
  rw [hG] at h
  -- factorization of 56 at 7 is 1, so 7^1 = 7
  have hfact : (Nat.factorization 56) 7 = 1 := by
    rw [show (56 : ℕ) = 2^3 * 7 by norm_num]
    rw [Nat.factorization_mul (by norm_num) (by norm_num)]
    rw [Nat.factorization_pow]
    simp [Nat.Prime.factorization (by decide : Nat.Prime 7),
      Nat.Prime.factorization (by decide : Nat.Prime 2)]
  rw [h, hfact, pow_one]

/-- A Sylow 2-subgroup of a group of order 56 has cardinality 8. -/
private lemma sylow2_card (hG : Nat.card G = 56) [Finite G] (P : Sylow 2 G) :
    Nat.card (P : Subgroup G) = 8 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Sylow.card_eq_multiplicity P
  rw [hG] at h
  have hfact : (Nat.factorization 56) 2 = 3 := by
    rw [show (56 : ℕ) = 2^3 * 7 by norm_num]
    rw [Nat.factorization_mul (by norm_num) (by norm_num)]
    rw [Nat.factorization_pow]
    simp [Nat.Prime.factorization (by decide : Nat.Prime 7),
      Nat.Prime.factorization (by decide : Nat.Prime 2)]
  rw [h, hfact]; rfl

/-- Each non-identity element of a Sylow 7-subgroup of a group of order 56 has order 7. -/
private lemma orderOf_eq_seven_of_mem_sylow7
    (hG : Nat.card G = 56) [Finite G] (P : Sylow 7 G)
    {x : G} (hx : x ∈ (P : Subgroup G)) (hx1 : x ≠ 1) :
    orderOf x = 7 := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hP : Nat.card (P : Subgroup G) = 7 := sylow7_card hG P
  -- Lift x to a non-identity element of P
  let y : (P : Subgroup G) := ⟨x, hx⟩
  have hy : y ≠ 1 := fun h => hx1 (by simpa [y] using congrArg Subtype.val h)
  -- Order of y in P equals order of x in G
  have horder : orderOf (y : G) = orderOf y := Subgroup.orderOf_coe y
  -- y has order dividing 7 (= card of P)
  have hdvd0 : orderOf y ∣ Nat.card (P : Subgroup G) := orderOf_dvd_natCard y
  have hdvd : orderOf y ∣ 7 := by rw [hP] at hdvd0; exact hdvd0
  have hpos : orderOf y ≠ 1 := fun h => hy (orderOf_eq_one_iff.mp h)
  rcases (Nat.dvd_prime (by decide)).mp hdvd with h | h
  · exact absurd h hpos
  · rw [horder, h]

/-- Distinct Sylow 7-subgroups of a group of order 56 intersect trivially. -/
private lemma sylow7_disjoint
    (hG : Nat.card G = 56) [Finite G] {P Q : Sylow 7 G} (hPQ : P ≠ Q) :
    Disjoint (P : Subgroup G) (Q : Subgroup G) := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [Subgroup.disjoint_def]
  intro x hxP hxQ
  by_contra hx1
  -- x has order 7 in both P and Q, so it generates each.
  have hordP : orderOf x = 7 := orderOf_eq_seven_of_mem_sylow7 hG P hxP hx1
  -- ⟨x⟩ ≤ P with both having card 7
  have hzpowP : Subgroup.zpowers x ≤ (P : Subgroup G) := by
    rw [Subgroup.zpowers_le]; exact hxP
  have hzpowQ : Subgroup.zpowers x ≤ (Q : Subgroup G) := by
    rw [Subgroup.zpowers_le]; exact hxQ
  have hzcard : Nat.card (Subgroup.zpowers x) = 7 := by
    rw [Nat.card_zpowers, hordP]
  have hPcard : Nat.card (P : Subgroup G) = 7 := sylow7_card hG P
  have hQcard : Nat.card (Q : Subgroup G) = 7 := sylow7_card hG Q
  -- ⟨x⟩ = P (since ⟨x⟩ ≤ P and |⟨x⟩| = |P|)
  have hzeqP : Subgroup.zpowers x = (P : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge hzpowP
    rw [hzcard, hPcard]
  have hzeqQ : Subgroup.zpowers x = (Q : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge hzpowQ
    rw [hzcard, hQcard]
  apply hPQ
  apply Sylow.ext
  rw [← hzeqP, hzeqQ]

/-- The set of elements of order 7 in G equals the disjoint union of (P \ {1}) over Sylow 7-subgroups. -/
private lemma orderSeven_eq_biUnion
    (hG : Nat.card G = 56) [Finite G] :
    {x : G | orderOf x = 7} = ⋃ P : Sylow 7 G, ((P : Subgroup G) : Set G) \ {1} := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_diff, Set.mem_singleton_iff,
    SetLike.mem_coe]
  constructor
  · intro hord
    -- ⟨x⟩ has order 7, hence is a 7-subgroup
    have hx_ne : x ≠ 1 := by
      intro h; rw [h, orderOf_one] at hord; exact absurd hord (by decide)
    have hzcard : Nat.card (Subgroup.zpowers x) = 7 := by
      rw [Nat.card_zpowers, hord]
    -- zpowers x is a 7-group, hence contained in some Sylow 7-subgroup
    have hzpg : IsPGroup 7 (Subgroup.zpowers x) := by
      rw [IsPGroup.iff_card]
      exact ⟨1, by rw [hzcard, pow_one]⟩
    obtain ⟨P, hP⟩ := IsPGroup.exists_le_sylow hzpg
    refine ⟨P, ?_, hx_ne⟩
    exact hP (Subgroup.mem_zpowers x)
  · rintro ⟨P, hxP, hx_ne⟩
    exact orderOf_eq_seven_of_mem_sylow7 hG P hxP hx_ne

end NotIsSimpleGroup56

open NotIsSimpleGroup56 in
/--
Prove that if $\#G = 56$ then $G$ is not simple.
-/
theorem not_isSimpleGroup_of_card_eq_56 {G : Type} [Group G] (hG : Nat.card G = 56) :
    ¬ IsSimpleGroup G := by
  haveI hfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  haveI hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hsimple
  obtain ⟨P7⟩ : Nonempty (Sylow 7 G) := inferInstance
  obtain ⟨P2⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hP7card : Nat.card (P7 : Subgroup G) = 7 := sylow7_card hG P7
  have hP2card : Nat.card (P2 : Subgroup G) = 8 := sylow2_card hG P2
  -- n_7 = card(Sylow 7 G), n_7 ≡ 1 [MOD 7], n_7 ∣ 8
  have hn7modeq : Nat.card (Sylow 7 G) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 G
  have hP7idx : (P7 : Subgroup G).index = 8 := by
    have := (P7 : Subgroup G).index_mul_card
    rw [hP7card, hG] at this
    omega
  have hn7dvd : Nat.card (Sylow 7 G) ∣ 8 := hP7idx ▸ P7.card_dvd_index
  -- divisors of 8 are 1, 2, 4, 8; mod 7 ≡ 1 ones are 1 and 8
  have hn7cases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
    set n := Nat.card (Sylow 7 G) with hn_def
    have h1 : n ∣ 8 := hn7dvd
    have h2 : n ≡ 1 [MOD 7] := hn7modeq
    have hub : n ≤ 8 := Nat.le_of_dvd (by decide) h1
    -- enumerate divisors of 8
    have hdivs : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
      interval_cases n <;> revert h1 <;> decide
    rcases hdivs with h | h | h | h
    · left; exact h
    · exfalso; rw [h] at h2; revert h2; decide
    · exfalso; rw [h] at h2; revert h2; decide
    · right; exact h
  rcases hn7cases with hn7eq1 | hn7eq8
  · -- Case n_7 = 1: P7 is normal of order 7; not ⊥ (card 7 ≠ 1) nor ⊤ (card 7 ≠ 56)
    haveI : Subsingleton (Sylow 7 G) :=
      Finite.card_le_one_iff_subsingleton.mp hn7eq1.le
    have hnormal : (P7 : Subgroup G).Normal := P7.normal_of_subsingleton
    rcases hsimple.eq_bot_or_eq_top_of_normal _ hnormal with h | h
    · rw [h, Subgroup.card_bot] at hP7card; exact absurd hP7card (by decide)
    · rw [h, Subgroup.card_top, hG] at hP7card; exact absurd hP7card (by decide)
  · -- Case n_7 = 8: by element counting, n_2 = 1.
    -- Step 1: card of order-7 elements is 48.
    haveI hfin7 : Fintype (Sylow 7 G) := Fintype.ofFinite _
    haveI hfinG : Fintype G := Fintype.ofFinite _
    -- Helper: each Sylow p-subgroup of order p is contained in complement of order-p elements (for q ≠ p)
    have hSubset : ∀ (P : Sylow 2 G), ((P : Subgroup G) : Set G) ⊆
        ({x : G | orderOf x = 7} : Set G)ᶜ := by
      intro P x hxP
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
      intro hord
      have hPcard : Nat.card (P : Subgroup G) = 8 := sylow2_card hG P
      have hsub : orderOf (⟨x, hxP⟩ : (P : Subgroup G)) ∣
          Nat.card (P : Subgroup G) := orderOf_dvd_natCard _
      rw [← Subgroup.orderOf_coe] at hsub
      change orderOf x ∣ _ at hsub
      rw [hord, hPcard] at hsub
      exact absurd hsub (by decide)
    have horder_card : ({x : G | orderOf x = 7} : Set G).ncard = 48 := by
      rw [orderSeven_eq_biUnion hG]
      rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) ?_]
      · have heach : ∀ P : Sylow 7 G,
            (((P : Subgroup G) : Set G) \ ({1} : Set G)).ncard = 6 := by
          intro P
          have hmem : (1 : G) ∈ ((P : Subgroup G) : Set G) := (P : Subgroup G).one_mem
          rw [Set.ncard_diff_singleton_of_mem hmem]
          have : ((P : Subgroup G) : Set G).ncard = Nat.card ↥(P : Subgroup G) :=
            (Nat.card_coe_set_eq _).symm
          rw [this, sylow7_card hG P]
        simp_rw [heach]
        rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card, hn7eq8]
        rfl
      · -- pairwise disjoint
        intro P Q hPQ
        show Disjoint (((P : Subgroup G) : Set G) \ {1}) (((Q : Subgroup G) : Set G) \ {1})
        have hd := sylow7_disjoint hG hPQ
        rw [Subgroup.disjoint_def] at hd
        rw [Set.disjoint_iff]
        rintro x ⟨⟨hxP, hx1⟩, ⟨hxQ, _⟩⟩
        exact hx1 (hd hxP hxQ)
    -- Step 3: complement has size 56 - 48 = 8
    have hcompl_card : (({x : G | orderOf x = 7} : Set G)ᶜ).ncard = 8 := by
      have hsum : ({x : G | orderOf x = 7} : Set G).ncard +
             (({x : G | orderOf x = 7} : Set G)ᶜ).ncard = Nat.card G := by
        rw [← Set.ncard_univ]
        rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _)]
        rw [Set.union_compl_self]
      rw [horder_card, hG] at hsum
      omega
    -- Step 4: Show all Sylow 2-subgroups have the same underlying set
    have hP2_unique : ∀ P : Sylow 2 G, ((P : Subgroup G) : Set G) =
        ({x : G | orderOf x = 7} : Set G)ᶜ := by
      intro P
      apply Set.eq_of_subset_of_ncard_le (hSubset P)
      rw [hcompl_card]
      have : ((P : Subgroup G) : Set G).ncard = Nat.card ↥(P : Subgroup G) :=
        (Nat.card_coe_set_eq _).symm
      rw [this, sylow2_card hG P]
    -- Step 5: Subsingleton (Sylow 2 G)
    haveI : Subsingleton (Sylow 2 G) := by
      refine ⟨fun P Q => ?_⟩
      apply Sylow.ext
      apply SetLike.coe_injective
      rw [hP2_unique P, hP2_unique Q]
    -- Step 6: P2 normal, contradicts simplicity
    have hnormal : (P2 : Subgroup G).Normal := P2.normal_of_subsingleton
    rcases hsimple.eq_bot_or_eq_top_of_normal _ hnormal with h | h
    · rw [h, Subgroup.card_bot] at hP2card; exact absurd hP2card (by decide)
    · rw [h, Subgroup.card_top, hG] at hP2card; exact absurd hP2card (by decide)
