import Mathlib

/--
Prove that the ring $\mathbb{Z}[\sqrt{-5}]$ is not a principal ideal domain.
-/
theorem not_isPrincipalIdealRing_Zsqrtd_neg_five : ¬IsPrincipalIdealRing (Zsqrtd (-5)) := by
  intro hPID
  have hd : (-5 : ℤ) ≤ 0 := by norm_num
  have hd' : (-5 : ℤ) < 0 := by norm_num
  -- Establish IsDomain so PID gives UFM (irreducible ↔ prime).
  haveI : NoZeroDivisors (Zsqrtd (-5)) := by
    refine ⟨?_⟩
    intro x y hxy
    rw [or_iff_not_imp_left]
    intro hx
    have hnx : x.norm ≠ 0 := fun hh => hx ((Zsqrtd.norm_eq_zero_iff hd' x).mp hh)
    have hxy' : (x * y).norm = 0 := by rw [hxy]; exact Zsqrtd.norm_zero
    rw [Zsqrtd.norm_mul] at hxy'
    have hyn : y.norm = 0 := (mul_eq_zero.mp hxy').resolve_left hnx
    exact (Zsqrtd.norm_eq_zero_iff hd' y).mp hyn
  haveI : IsDomain (Zsqrtd (-5)) := NoZeroDivisors.to_isDomain _
  haveI : UniqueFactorizationMonoid (Zsqrtd (-5)) := PrincipalIdealRing.to_uniqueFactorizationMonoid
  -- No element of ℤ[√-5] has norm 2.
  have no_norm_two : ¬ ∃ z : Zsqrtd (-5), z.norm = 2 := by
    rintro ⟨z, hz⟩
    rw [Zsqrtd.norm_def] at hz
    have h : z.re * z.re + 5 * z.im * z.im = 2 := by linarith
    have him_sq : z.im * z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him : z.im = 0 := mul_self_eq_zero.mp him_sq
    rw [him] at h
    simp at h
    have h2 : (2 : ℤ) ∣ z.re * z.re := ⟨1, by linarith⟩
    have h2re : (2 : ℤ) ∣ z.re := by
      have hp : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact hp.dvd_of_dvd_pow (by rw [sq]; exact h2)
    obtain ⟨k, hk⟩ := h2re
    rw [hk] at h
    have h2k : 2 * (k * k) = 1 := by linarith
    omega
  have hn2 : ((2 : Zsqrtd (-5))).norm = 4 := by
    show ((2 : ℤ) : Zsqrtd (-5)).norm = 4
    rw [Zsqrtd.norm_intCast]; rfl
  -- 2 is irreducible: norm 4, and the only factor norms are 1, 2, 4 — but 2 is excluded.
  have h2_irr : Irreducible (2 : Zsqrtd (-5)) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h := (Zsqrtd.norm_eq_one_iff' hd 2).mpr hu
      rw [hn2] at h
      exact absurd h (by norm_num)
    · intro a b hab
      have hN : a.norm * b.norm = 4 := by
        rw [← Zsqrtd.norm_mul, ← hab, hn2]
      have ha_nn : 0 ≤ a.norm := Zsqrtd.norm_nonneg hd a
      have hb_nn : 0 ≤ b.norm := Zsqrtd.norm_nonneg hd b
      by_cases ha1 : a.norm = 1
      · left; exact (Zsqrtd.norm_eq_one_iff' hd a).mp ha1
      by_cases hb1 : b.norm = 1
      · right; exact (Zsqrtd.norm_eq_one_iff' hd b).mp hb1
      have ha_pos : a.norm ≠ 0 := by
        intro h; rw [h, zero_mul] at hN; exact absurd hN (by norm_num)
      have ha_ge_2 : a.norm ≥ 2 := by omega
      have hb_pos : b.norm ≠ 0 := by
        intro h; rw [h, mul_zero] at hN; exact absurd hN (by norm_num)
      have hb_ge_2 : b.norm ≥ 2 := by omega
      have ha_eq : a.norm = 2 := by nlinarith
      exact absurd ⟨a, ha_eq⟩ no_norm_two
  -- In a UFD, irreducible elements are prime.
  have h2_prime : Prime (2 : Zsqrtd (-5)) := h2_irr.prime
  -- Helper: 2 * c = ⟨2 * c.re, 2 * c.im⟩ in ℤ[√-5].
  have hmul2 : ∀ c : Zsqrtd (-5), (2 : Zsqrtd (-5)) * c = ⟨2 * c.re, 2 * c.im⟩ := by
    intro c
    ext
    · show ((2 : ℤ) : Zsqrtd (-5)).re * c.re + (-5) * ((2 : ℤ) : Zsqrtd (-5)).im * c.im = 2 * c.re
      simp
    · show ((2 : ℤ) : Zsqrtd (-5)).re * c.im + ((2 : ℤ) : Zsqrtd (-5)).im * c.re = 2 * c.im
      simp
  -- 2 divides (1+√-5)(1-√-5) = 6.
  have h2_dvd : (2 : Zsqrtd (-5)) ∣ (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ := by
    have heq : (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ = (6 : Zsqrtd (-5)) := by ext <;> simp
    rw [heq]
    exact ⟨3, by norm_num⟩
  -- 2 divides neither factor: 2 * c.re = 1 has no integer solution.
  have h2_ndvd_α : ¬ (2 : Zsqrtd (-5)) ∣ ⟨1, 1⟩ := by
    rintro ⟨c, hc⟩
    rw [hmul2] at hc
    have : (1 : ℤ) = 2 * c.re := congr_arg Zsqrtd.re hc
    omega
  have h2_ndvd_β : ¬ (2 : Zsqrtd (-5)) ∣ ⟨1, -1⟩ := by
    rintro ⟨c, hc⟩
    rw [hmul2] at hc
    have : (1 : ℤ) = 2 * c.re := congr_arg Zsqrtd.re hc
    omega
  rcases h2_prime.2.2 _ _ h2_dvd with h | h
  · exact h2_ndvd_α h
  · exact h2_ndvd_β h
