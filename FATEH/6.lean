import Mathlib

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
      sorry
