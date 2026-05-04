import Mathlib

namespace ExistsSumTwoSquaresHelpers

/-- For an odd prime `p` with `p ≡ 1 (mod 3)`, there is `u : ℤ` with `p ∣ u^2 + 3`. -/
lemma exists_sq_eq_neg_three_int {p : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1) :
    ∃ u : ℤ, (p : ℤ) ∣ u ^ 2 + 3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  -- Use HasEnoughRootsOfUnity (ZMod p) (p-1) → restrict to 3 since 3 ∣ p-1
  have hpge : 1 < p := hp.one_lt
  have h3dvd : (3 : ℕ) ∣ p - 1 := by omega
  haveI : NeZero (3 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (p - 1) := ⟨by omega⟩
  haveI hRoots3 : HasEnoughRootsOfUnity (ZMod p) 3 :=
    HasEnoughRootsOfUnity.of_dvd (ZMod p) h3dvd
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ZMod p) 3
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hωne1 : ω ≠ 1 := by
    intro h
    have horder : orderOf ω = 3 := IsPrimitiveRoot.iff_orderOf.mp hω
    rw [h, orderOf_one] at horder; norm_num at horder
  have hωquad : ω ^ 2 + ω + 1 = 0 := by
    have hfact : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      have h1 : ω ^ 3 - 1 = 0 := by rw [hω3]; ring
      linear_combination h1
    rcases mul_eq_zero.mp hfact with h | h
    · exact absurd (sub_eq_zero.mp h) hωne1
    · exact h
  have hsqU : (2 * ω + 1) ^ 2 = -3 := by linear_combination 4 * hωquad
  set U : ZMod p := 2 * ω + 1
  have hUsq : U ^ 2 = -3 := hsqU
  refine ⟨(U.valMinAbs : ℤ), ?_⟩
  have hu_eq : ((U.valMinAbs : ℤ) : ZMod p) = U := ZMod.coe_valMinAbs U
  have h0 : (((U.valMinAbs : ℤ) ^ 2 + 3 : ℤ) : ZMod p) = 0 := by
    have : ((U.valMinAbs : ℤ) : ZMod p) ^ 2 + 3 = 0 := by
      rw [hu_eq, hUsq]; ring
    push_cast
    convert this using 1
    push_cast; ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0

/-- Pigeonhole/Thue: For prime `p` and `U : ZMod p`, there exist integers `S, T` not both zero,
with `|S|, |T| ≤ √p`, and `S ≡ U * T (mod p)`. -/
lemma thue_pigeonhole {p : ℕ} (hp : p.Prime) (U : ZMod p) :
    ∃ S T : ℤ, ¬ (S = 0 ∧ T = 0) ∧ S.natAbs ≤ p.sqrt ∧ T.natAbs ≤ p.sqrt ∧
      (S : ZMod p) = U * (T : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set n : ℕ := p.sqrt with hn_def
  have hn_box : (n + 1) * (n + 1) > p := by
    have := Nat.lt_succ_sqrt' p
    rw [pow_two] at this
    exact this
  have hbox : Fintype.card (Fin (n+1) × Fin (n+1)) > Fintype.card (ZMod p) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]; exact hn_box
  let f : Fin (n+1) × Fin (n+1) → ZMod p :=
    fun st => (st.1.val : ZMod p) - U * (st.2.val : ZMod p)
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    exact absurd (Fintype.card_le_of_injective _ hinj) (not_le.mpr hbox)
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨st1, st2, heq, hne⟩ := hnotinj
  refine ⟨(st1.1.val : ℤ) - (st2.1.val : ℤ), (st1.2.val : ℤ) - (st2.2.val : ℤ), ?_, ?_, ?_, ?_⟩
  · rintro ⟨hS0, hT0⟩
    apply hne
    have h1 : st1.1.val = st2.1.val := by
      have h := hS0; push_cast at h; omega
    have h2 : st1.2.val = st2.2.val := by
      have h := hT0; push_cast at h; omega
    exact Prod.ext (Fin.val_injective h1) (Fin.val_injective h2)
  · -- |S| ≤ n
    have h1 : st1.1.val ≤ n := Nat.le_of_lt_succ st1.1.isLt
    have h2 : st2.1.val ≤ n := Nat.le_of_lt_succ st2.1.isLt
    omega
  · -- |T| ≤ n
    have h1 : st1.2.val ≤ n := Nat.le_of_lt_succ st1.2.isLt
    have h2 : st2.2.val ≤ n := Nat.le_of_lt_succ st2.2.isLt
    omega
  · push_cast
    have heq' : (st1.1.val : ZMod p) - U * st1.2.val = (st2.1.val : ZMod p) - U * st2.2.val := heq
    linear_combination heq'

end ExistsSumTwoSquaresHelpers

/--
Show that a prime $p$ can be written as $p = a^2+ab+b^2$ with $a,b \in \mathbb{Z}$ if and only
if $p=3$ or $p \equiv 1 \pmod 3$.
-/
theorem exists_sum_two_squares_iff_mod_three_eq_one (p : ℕ) (hp : p.Prime) :
    (∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = p) ↔ p = 3 ∨ p % 3 = 1 := by
  refine ⟨?_, ?_⟩
  · -- Forward: a^2 + ab + b^2 ≡ (a-b)^2 (mod 3) ∈ {0,1}, so p%3 ∈ {0,1}
    rintro ⟨a, b, hab⟩
    have hp3 : (p : ZMod 3) = ((a - b : ℤ) : ZMod 3) ^ 2 := by
      have hcast : ((a^2 + a*b + b^2 : ℤ) : ZMod 3) = ((p : ℕ) : ZMod 3) := by
        rw [hab]; push_cast; ring
      have hring : ((a^2 + a*b + b^2 : ℤ) : ZMod 3) = ((a - b : ℤ) : ZMod 3) ^ 2 := by
        push_cast
        have h3z : (3 : ZMod 3) = 0 := by decide
        linear_combination ((a : ZMod 3) * (b : ZMod 3)) * h3z
      exact hcast.symm.trans hring
    -- (a-b)^2 in ZMod 3 is in {0, 1}
    have hsq : ((a - b : ℤ) : ZMod 3) ^ 2 = 0 ∨ ((a - b : ℤ) : ZMod 3) ^ 2 = 1 := by
      have : ∀ x : ZMod 3, x^2 = 0 ∨ x^2 = 1 := by decide
      exact this _
    rcases hsq with h0 | h1
    · -- p ≡ 0 mod 3, so p = 3
      left
      rw [h0] at hp3
      have hpdvd : (3 : ℕ) ∣ p := (ZMod.natCast_eq_zero_iff p 3).mp hp3
      exact ((hp.eq_one_or_self_of_dvd 3 hpdvd).resolve_left (by norm_num)).symm
    · -- p ≡ 1 mod 3
      right
      rw [h1] at hp3
      have : (p : ZMod 3) = ((1 : ℕ) : ZMod 3) := by exact_mod_cast hp3
      rwa [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at this
  · -- Reverse direction
    rintro (rfl | hp1)
    · exact ⟨1, 1, by norm_num⟩
    · -- p ≡ 1 mod 3: hard direction
      have hpne3 : p ≠ 3 := fun h => by rw [h] at hp1; norm_num at hp1
      have hpne2 : p ≠ 2 := fun h => by rw [h] at hp1; norm_num at hp1
      haveI hp_fact : Fact p.Prime := ⟨hp⟩
      -- Step 1: Find u : ℤ with p ∣ u^2 + 3
      obtain ⟨u, hu⟩ := ExistsSumTwoSquaresHelpers.exists_sq_eq_neg_three_int hp hp1
      -- Step 2: Pigeonhole / Thue's lemma applied to U = u : ZMod p
      set U : ZMod p := (u : ZMod p) with hU_def
      have hUsq : U ^ 2 = -3 := by
        have h0 : ((u ^ 2 + 3 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu
        push_cast at h0
        linear_combination h0
      obtain ⟨S, T, hST_ne, hS_bnd, hT_bnd, hSmodU⟩ :=
        ExistsSumTwoSquaresHelpers.thue_pigeonhole hp U
      -- Step 3: p ∣ S² + 3 T²
      have hpdvd_form : (p : ℤ) ∣ S ^ 2 + 3 * T ^ 2 := by
        have h0 : ((S ^ 2 + 3 * T ^ 2 : ℤ) : ZMod p) = 0 := by
          push_cast
          have h_eq : (S : ZMod p) ^ 2 = -3 * (T : ZMod p) ^ 2 := by
            rw [hSmodU]; rw [show (U * (T : ZMod p)) ^ 2 = U ^ 2 * (T : ZMod p) ^ 2 from by ring]
            rw [hUsq]
          linear_combination h_eq
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      -- Step 4: 0 < S² + 3T² < 4p
      have hpos_sum : 0 < S ^ 2 + 3 * T ^ 2 := by
        rcases (em (S = 0)) with hS0 | hSnz
        · rcases (em (T = 0)) with hT0 | hTnz
          · exact absurd ⟨hS0, hT0⟩ hST_ne
          · have hT2 : 0 < T ^ 2 := by positivity
            nlinarith [sq_nonneg S]
        · have hS2 : 0 < S ^ 2 := by positivity
          nlinarith [sq_nonneg T]
      -- p prime ≥ 2 ⟹ p is not a perfect square ⟹ n² < p (where n = sqrt p)
      set n := p.sqrt with hn_def
      have hn_sq_le : n * n ≤ p := by
        have := Nat.sqrt_le' p; rw [pow_two] at this; exact this
      have hp_not_sq : n * n ≠ p := by
        intro hm
        rcases hp.eq_one_or_self_of_dvd n ⟨n, hm.symm⟩ with h1 | h1
        · rw [h1] at hm; have := hp.one_lt; omega
        · rw [h1] at hm
          have : p * p ≠ p := by nlinarith [hp.one_lt]
          exact this hm
      have hn_sq_lt : n * n < p := lt_of_le_of_ne hn_sq_le hp_not_sq
      -- Bounds: S^2 ≤ |S|^2 ≤ n*n < p, similarly T
      have hS_sq_lt : S ^ 2 < p := by
        have hSnat : S ^ 2 = ((S.natAbs : ℤ)) ^ 2 := (Int.natAbs_pow_two S).symm
        rw [hSnat]
        have h2 : S.natAbs ^ 2 < p := by
          rw [pow_two]
          calc S.natAbs * S.natAbs ≤ n * n := Nat.mul_le_mul hS_bnd hS_bnd
            _ < p := hn_sq_lt
        exact_mod_cast h2
      have hT_sq_lt : T ^ 2 < p := by
        have hTnat : T ^ 2 = ((T.natAbs : ℤ)) ^ 2 := (Int.natAbs_pow_two T).symm
        rw [hTnat]
        have h2 : T.natAbs ^ 2 < p := by
          rw [pow_two]
          calc T.natAbs * T.natAbs ≤ n * n := Nat.mul_le_mul hT_bnd hT_bnd
            _ < p := hn_sq_lt
        exact_mod_cast h2
      have hSum_lt : S ^ 2 + 3 * T ^ 2 < 4 * p := by linarith
      -- Step 5: S² + 3T² = k p with k ∈ {1, 2, 3}
      obtain ⟨k, hk_eq⟩ := hpdvd_form
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hk_pos : 0 < k := by
        rcases lt_trichotomy k 0 with hneg | hz | hpos
        · exfalso; nlinarith [hk_eq]
        · exfalso; rw [hz, mul_zero] at hk_eq; linarith
        · exact hpos
      have hk_lt : k < 4 := by
        by_contra h
        push_neg at h
        have h4 : 4 * (p : ℤ) ≤ p * k := by nlinarith
        nlinarith [hSum_lt, hk_eq]
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with hk1 | hk2 | hk3
      · -- Case k = 1: S² + 3T² = p
        rw [hk1, mul_one] at hk_eq
        refine ⟨S - T, 2 * T, ?_⟩
        linear_combination hk_eq
      · -- Case k = 2: contradiction by parity
        exfalso
        have hpodd : Odd p := hp.odd_of_ne_two hpne2
        have hk_eq2 : S ^ 2 + 3 * T ^ 2 = 2 * p := by rw [hk2] at hk_eq; linarith
        -- S² + 3T² ≡ 2p ≡ 2 (mod 4) since p odd
        -- But mod 4: S² + 3T² is 0, 1, 4 = 0, or 4 = 0; never 2. Concretely:
        -- S even, T even: S²+3T² ≡ 0 (mod 4). 2p ≡ 2. ❌
        -- S even, T odd: S²+3T² ≡ 0 + 3 = 3 (mod 4). ❌
        -- S odd, T even: S²+3T² ≡ 1 + 0 = 1 (mod 4). ❌
        -- S odd, T odd: S²+3T² ≡ 1 + 3 = 4 = 0 (mod 4). ❌
        have h2p4 : (2 * (p : ℤ)) % 4 = 2 := by
          obtain ⟨k, hk⟩ := hpodd
          have : (p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
          rw [this]; ring_nf; omega
        have hSsq4 : S ^ 2 % 4 = 0 ∨ S ^ 2 % 4 = 1 := by
          have hsqeq : S ^ 2 % 4 = (S % 4) ^ 2 % 4 := by
            rw [pow_two, Int.mul_emod, ← pow_two]
          have hSm : S % 4 = 0 ∨ S % 4 = 1 ∨ S % 4 = 2 ∨ S % 4 = 3 := by omega
          rcases hSm with h | h | h | h <;> rw [hsqeq, h] <;> decide
        have hTsq4 : T ^ 2 % 4 = 0 ∨ T ^ 2 % 4 = 1 := by
          have hsqeq : T ^ 2 % 4 = (T % 4) ^ 2 % 4 := by
            rw [pow_two, Int.mul_emod, ← pow_two]
          have hTm : T % 4 = 0 ∨ T % 4 = 1 ∨ T % 4 = 2 ∨ T % 4 = 3 := by omega
          rcases hTm with h | h | h | h <;> rw [hsqeq, h] <;> decide
        -- (S² + 3T²) % 4 ∈ {0, 1, 3}
        have hsum4 : (S ^ 2 + 3 * T ^ 2) % 4 ≠ 2 := by
          rcases hSsq4 with hS | hS <;> rcases hTsq4 with hT | hT <;> omega
        rw [hk_eq2] at hsum4
        exact hsum4 h2p4
      · -- Case k = 3: 3 ∣ S, conversion
        rw [hk3] at hk_eq
        have h3dvdSsq : (3 : ℤ) ∣ S ^ 2 := by
          have h1 : (3 : ℤ) ∣ S ^ 2 + 3 * T ^ 2 := ⟨p, by linarith⟩
          have h2 : (3 : ℤ) ∣ 3 * T ^ 2 := ⟨T ^ 2, by ring⟩
          have : (3 : ℤ) ∣ S ^ 2 + 3 * T ^ 2 - 3 * T ^ 2 := dvd_sub h1 h2
          simpa using this
        have h3dvdS : (3 : ℤ) ∣ S := Int.prime_three.dvd_of_dvd_pow h3dvdSsq
        obtain ⟨s', hs'⟩ := h3dvdS
        rw [hs'] at hk_eq
        have hT_sq_p : T ^ 2 + 3 * s' ^ 2 = p := by linarith
        refine ⟨T - s', 2 * s', ?_⟩
        linear_combination hT_sq_p
