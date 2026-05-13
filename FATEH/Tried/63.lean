import Mathlib

open Polynomial
/--
Let \( f \in \mathbb{Q}[X] \) and \( \xi \in \mathbb{C} \) be a root of unity. Show that \( f(\xi) \neq 2^{\frac{1}{4}} \).
-/
/-
Proof strategy:
  Suppose `f(ξ) = 2^(1/4)`. Since `ξ` is a root of unity in ℂ, it lies in some
  cyclotomic field `ℚ(ζ_m)` (with `m = orderOf ξ`). Hence `f(ξ) ∈ ℚ(ζ_m)`. So
  `2^(1/4) ∈ ℚ(ζ_m)`. But `ℚ(ζ_m)/ℚ` is an abelian Galois extension
  (`IsCyclotomicExtension.isAbelianGalois`), and every subextension of an abelian
  Galois extension is itself Galois (normal) over ℚ. Yet `ℚ(2^(1/4))/ℚ` is *not*
  normal — its Galois closure adjoins `i` and has Galois group `D₄`. Contradiction.

  Formalising this requires substantial infrastructure:
    • lift `ξ : ℂˣ` to a primitive root of unity of its order, get
      `IsCyclotomicExtension {orderOf ξ} ℚ (ℚ(ξ))` ↪ `ℂ`;
    • derive `IsAbelianGalois ℚ ℚ(ξ)` and `IsGalois ℚ ℚ(2^(1/4))` from a hypothesis
      `2^(1/4) ∈ ℚ(ξ)`;
    • exhibit a ℚ-embedding `ℚ(2^(1/4)) →ₐ[ℚ] ℂ` whose image differs from `ℚ(2^(1/4))`
      (e.g. sending `2^(1/4) ↦ Complex.I * 2^(1/4)`), contradicting normality.

  This is a research-level formalisation outside the scope of a single autoprove cycle.
-/
theorem eval₂_algebraMap_ne_two_pow_one_dvd_four {n : ℕ} (hn : 1 ≤ n) (f : ℚ[X]) (ξ : ℂˣ)
    (h : ξ ∈ rootsOfUnity n ℂ) : f.eval₂ (algebraMap ℚ ℂ) ξ ≠ (2 : ℂ) ^ ((1 : ℂ) / 4) := by
  sorry
