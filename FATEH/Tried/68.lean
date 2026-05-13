import Mathlib

open Ideal
/--
Let $A$ be a Noetherian ring and let $x \in A$ be an element which is
neither a unit nor a zero-divisor. Prove that the ideals $xA$ and $x^nA$
for $n = 1, 2, \dots$ have the same prime divisors:
\[
\operatorname{Ass}_A(A/xA) = \operatorname{Ass}_A(A/x^nA).
\]
-/
theorem associatedPrimes_quot_span_eq_quot_span_pow {A : Type} [CommRing A] [IsNoetherianRing A]
    (x : A) (hx : x ∈ nonZeroDivisors A) (hx' : ¬ IsUnit x) (n : ℕ) (h : n ≥ 1) :
    associatedPrimes A (A ⧸ span {x}) = associatedPrimes A (A ⧸ span {x ^ n}) := by
  induction n, h using Nat.le_induction with
  | base => rw [pow_one]
  | succ n hn ih =>
    have hf_mem : ∀ a ∈ (span {x ^ n} : Ideal A),
        (LinearMap.lsmul A A x) a ∈ (span {x ^ (n + 1)} : Ideal A) := by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨c, hc⟩ := ha
      rw [LinearMap.lsmul_apply, hc, Ideal.mem_span_singleton]
      exact ⟨c, by rw [smul_eq_mul, pow_succ]; ring⟩
    set f : (A ⧸ (span {x ^ n} : Ideal A)) →ₗ[A] (A ⧸ (span {x ^ (n + 1)} : Ideal A)) :=
      Submodule.mapQ _ _ (LinearMap.lsmul A A x) (fun a ha => hf_mem a ha) with hf_def
    have hsub : (span {x ^ (n + 1)} : Ideal A) ≤ span {x} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨x ^ n, by rw [pow_succ, mul_comm]⟩
    set g : (A ⧸ (span {x ^ (n + 1)} : Ideal A)) →ₗ[A] (A ⧸ (span {x} : Ideal A)) :=
      Submodule.mapQ _ _ LinearMap.id (fun a ha => hsub ha) with hg_def
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [hf_def, Submodule.mapQ_apply] at hy
      rw [Submodule.Quotient.mk_eq_zero] at hy ⊢
      rw [Ideal.mem_span_singleton] at hy ⊢
      obtain ⟨c, hc⟩ := hy
      refine ⟨c, ?_⟩
      rw [LinearMap.lsmul_apply, smul_eq_mul, pow_succ] at hc
      exact (mul_cancel_left_mem_nonZeroDivisors hx).mp (by linear_combination hc)
    have hexact : Function.Exact f g := by
      intro y
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [hg_def, Submodule.mapQ_apply, LinearMap.id_apply,
          Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨Submodule.Quotient.mk c, ?_⟩
        rw [hf_def, Submodule.mapQ_apply, LinearMap.lsmul_apply, smul_eq_mul]
        exact (Submodule.Quotient.eq _).mpr (by
          rw [hc, Ideal.mem_span_singleton]; exact ⟨0, by ring⟩) |>.symm
      · rintro ⟨z, hz⟩
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rw [hf_def, Submodule.mapQ_apply, LinearMap.lsmul_apply, smul_eq_mul] at hz
        rw [Submodule.Quotient.eq, Ideal.mem_span_singleton] at hz
        obtain ⟨c, hc⟩ := hz
        refine ⟨b - x ^ n * c, ?_⟩
        rw [pow_succ] at hc
        linear_combination -hc
    have h1 := associatedPrimes.subset_of_injective hf_inj
    have h2 := associatedPrimes.subset_union_of_exact hf_inj hexact
    apply Set.Subset.antisymm
    · rw [ih]; exact h1
    · intro p hp
      rcases h2 hp with hp | hp
      · rw [ih]; exact hp
      · exact hp
