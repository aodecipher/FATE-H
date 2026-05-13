import Mathlib

open Polynomial
/--
Let $R=\mathbb{Z}+x\mathbb{Q}[x]\subset \mathbb{Q}[x]$be the set of polynomials in x with rational
coefficients whose constant term is an integer. Prove that $R$ is not a U.F.D.
-/
theorem not_uniqueFactorizationMonoid_adjoin_int : ¬ UniqueFactorizationMonoid
    (Algebra.adjoin ℤ ({f | ∃ h : ℚ[X], f = X * h} : Set ℚ[X])) := by
  set S : Set ℚ[X] := {f | ∃ h : ℚ[X], f = X * h} with hS_def
  set R := Algebra.adjoin ℤ S with hR_def
  intro hUFM
  -- All elements of R have integer constant term
  have h_int_const : ∀ x ∈ R, ∃ n : ℤ, (x : ℚ[X]).coeff 0 = (n : ℚ) := by
    intro x hx
    refine Algebra.adjoin_induction
      (fun f hf => ?_) (fun r => ?_) (fun x y _ _ => ?_) (fun x y _ _ => ?_) hx
    · obtain ⟨h, rfl⟩ := hf
      exact ⟨0, by rw [mul_coeff_zero, coeff_X_zero, zero_mul]; norm_cast⟩
    · refine ⟨r, ?_⟩
      simp
    · rintro ⟨n, hn⟩ ⟨m, hm⟩
      exact ⟨n + m, by rw [coeff_add, hn, hm]; push_cast; ring⟩
    · rintro ⟨n, hn⟩ ⟨m, hm⟩
      exact ⟨n * m, by rw [mul_coeff_zero, hn, hm]; push_cast; ring⟩
  -- 2 is not a unit in R
  have h2_nonunit : ¬ IsUnit (2 : R) := by
    rintro ⟨u, hu⟩
    -- u : Rˣ, ↑u = (2 : R). Get the inverse and lift to ℚ[X].
    have hval : ((u : R) : ℚ[X]) = (2 : ℚ[X]) := by
      rw [hu]; rfl
    have h11 : ((u⁻¹ : Rˣ) : R) * (2 : R) = 1 := by
      rw [← hu]; exact u.inv_mul
    have h1' : (((u⁻¹ : Rˣ) : R) : ℚ[X]) * (2 : ℚ[X]) = 1 := by
      have := congrArg (fun (x : R) => (x : ℚ[X])) h11
      push_cast at this
      exact this
    have hmem : (((u⁻¹ : Rˣ) : R) : ℚ[X]) ∈ R := ((u⁻¹ : Rˣ) : R).property
    obtain ⟨n, hn⟩ := h_int_const _ hmem
    -- coeff 0 of (u⁻¹).val * 2 = (u⁻¹).val.coeff 0 * 2 = 1, so coeff 0 = 1/2
    have h_half : (((u⁻¹ : Rˣ) : R) : ℚ[X]).coeff 0 = (1/2 : ℚ) := by
      have h_eq := congrArg (fun p : ℚ[X] => p.coeff 0) h1'
      simp at h_eq
      linarith
    rw [h_half] at hn
    -- (n : ℚ) = 1/2, contradiction since n : ℤ
    have hn_int : ((n : ℚ)).den = 1 := Rat.den_intCast n
    rw [← hn] at hn_int
    norm_num at hn_int
  -- Construct the chain a_n = X * (1/2)^n in R
  have ha_mem : ∀ n : ℕ, X * (C (1/2 : ℚ))^n ∈ R :=
    fun n => Algebra.subset_adjoin ⟨(C (1/2 : ℚ))^n, rfl⟩
  let a : ℕ → R := fun n => ⟨X * (C (1/2 : ℚ))^n, ha_mem n⟩
  -- a n ≠ 0
  have h_ne_zero : ∀ n, a n ≠ 0 := by
    intro n h
    have hval : (X * (C (1/2 : ℚ))^n : ℚ[X]) = 0 := by
      have := congrArg (fun (x : R) => (x : ℚ[X])) h
      simpa [a] using this
    have hX : (X : ℚ[X]) ≠ 0 := X_ne_zero
    have hp : (C (1/2 : ℚ))^n ≠ (0 : ℚ[X]) := by
      apply pow_ne_zero
      intro hc
      have := congrArg (fun p : ℚ[X] => p.coeff 0) hc
      simp at this
    exact (mul_ne_zero hX hp) hval
  -- a n = a (n+1) * 2 in R
  have h_chain : ∀ n, a n = a (n+1) * 2 := by
    intro n
    apply Subtype.ext
    show X * (C (1/2 : ℚ))^n = (X * (C (1/2 : ℚ))^(n+1)) * 2
    rw [pow_succ]
    have h : C (1/2 : ℚ) * 2 = (1 : ℚ[X]) := by
      show C (1/2 : ℚ) * (C 2) = 1
      rw [← map_mul]; norm_num
    linear_combination -X * (C (1/2 : ℚ))^n * h
  -- Apply well-foundedness
  have hwf : WellFounded (DvdNotUnit (α := R)) := wellFounded_dvdNotUnit
  obtain ⟨m, ⟨k, hk⟩, hmin⟩ := hwf.has_min (Set.range a) ⟨a 0, 0, rfl⟩
  apply hmin (a (k+1)) ⟨k+1, rfl⟩
  refine ⟨h_ne_zero (k+1), 2, h2_nonunit, ?_⟩
  rw [← hk]
  exact h_chain k
