import Mathlib

open Polynomial
open scoped IntermediateField

/--
Let $E$ be the splitting field of
\[
f(x) = \frac{x^7 - 1}{x - 1} = x^6 + x^5 + x^4 + x^3 + x^2 + x + 1
\]
over $\mathbb{Q}$. Let $\zeta$ be a zero of $f(x)$, i.e., a primitive seventh root of $1$.
Let $\beta = \zeta + \zeta^2 + \zeta^4$. Show that the intermediate field $\mathbb{Q}(\beta)$
is actually $\mathbb{Q}(\sqrt{-7})$.
-/
theorem nonempty_ringEquiv_adjoin_pow_two_add_seven {E : Type} [Field E] [Algebra ℚ E]
    [IsCyclotomicExtension {7} ℚ E] (ζ : E)
    (h : IsPrimitiveRoot ζ 7) (β : E) (hb : β = ζ + ζ ^ 2 + ζ ^ 4) :
    Nonempty (ℚ⟮β⟯ ≃+* AdjoinRoot (X ^ 2 + 7 : ℚ[X])) := by
  haveI : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {7} ℚ E
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  -- Step 1: Gauss-sum identity β² + β + 2 = 0.
  have hζ7 : ζ ^ 7 = 1 := h.pow_eq_one
  have hζ8 : ζ ^ 8 = ζ := by
    show ζ ^ (7 + 1) = ζ; rw [pow_add, hζ7, one_mul, pow_one]
  have hgs : (1 : E) + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    have hsum := h.geom_sum_eq_zero (by norm_num : 1 < 7)
    simpa [Finset.sum_range_succ, pow_zero, pow_one] using hsum
  have key : β ^ 2 + β + 2 = 0 := by
    rw [hb]
    have expand : (ζ + ζ ^ 2 + ζ ^ 4) ^ 2 + (ζ + ζ ^ 2 + ζ ^ 4) + 2 =
        2 * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) + (ζ ^ 8 - ζ) := by ring
    rw [expand, hgs, mul_zero, zero_add, hζ8, sub_self]
  -- Step 2: γ := 2β + 1 is a root of X² + 7.
  set γ : E := 2 * β + 1 with hγdef
  have hγ_eval : aeval γ (X ^ 2 + 7 : ℚ[X]) = 0 := by
    have hsimp : aeval γ (X ^ 2 + 7 : ℚ[X]) = γ ^ 2 + 7 := by
      simp [show (7 : ℚ[X]) = C 7 from rfl, aeval_C]
    rw [hsimp]; linear_combination 4 * key
  -- Step 3: γ is integral over ℚ (E is finite-dimensional over ℚ).
  have hγ_int : IsIntegral ℚ γ := IsIntegral.of_finite ℚ γ
  -- Step 4: X² + 7 is monic and irreducible over ℚ.
  have hmonic : (X ^ 2 + 7 : ℚ[X]).Monic := by
    show (X ^ 2 + C (7 : ℚ)).Monic
    exact monic_X_pow_add_C 7 (by norm_num)
  have hirr : Irreducible (X ^ 2 + 7 : ℚ[X]) := by
    show Irreducible (X ^ 2 + C (7 : ℚ))
    have hmon : (X ^ 2 + C (7 : ℚ)).Monic := monic_X_pow_add_C 7 (by norm_num)
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three
          (by rw [natDegree_X_pow_add_C]) (by rw [natDegree_X_pow_add_C]; norm_num)]
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [mem_roots hmon.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_C] at hq
    have : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
    linarith
  -- Step 5: Conclude minpoly ℚ γ = X² + 7.
  have h_minpoly_eq : minpoly ℚ γ = X ^ 2 + 7 :=
    (minpoly.eq_of_irreducible_of_monic hirr hγ_eval hmonic).symm
  -- Step 6: ℚ⟮γ⟯ = ℚ⟮β⟯ by mutual inclusion (γ = 2β+1, β = (γ-1)/2).
  have h2E : (2 : E) ≠ 0 := two_ne_zero
  have hfields : (ℚ⟮γ⟯ : IntermediateField ℚ E) = ℚ⟮β⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hβ_mem : β ∈ (ℚ⟮β⟯ : IntermediateField ℚ E) :=
        IntermediateField.mem_adjoin_simple_self ℚ β
      show (2 * β + 1 : E) ∈ (ℚ⟮β⟯ : IntermediateField ℚ E)
      have h2 : (2 : E) ∈ (ℚ⟮β⟯ : IntermediateField ℚ E) := by
        have h2eq : (2 : E) = algebraMap ℚ E 2 := by simp
        rw [h2eq]; exact (ℚ⟮β⟯ : IntermediateField ℚ E).algebraMap_mem 2
      exact add_mem (mul_mem h2 hβ_mem) (one_mem _)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hγ_mem : γ ∈ (ℚ⟮γ⟯ : IntermediateField ℚ E) :=
        IntermediateField.mem_adjoin_simple_self ℚ γ
      have hβ_eq : β = (γ - 1) / 2 := by
        rw [hγdef, add_sub_cancel_right]
        exact (mul_div_cancel_left₀ β h2E).symm
      rw [hβ_eq]
      have h2 : (2 : E) ∈ (ℚ⟮γ⟯ : IntermediateField ℚ E) := by
        have h2eq : (2 : E) = algebraMap ℚ E 2 := by simp
        rw [h2eq]; exact (ℚ⟮γ⟯ : IntermediateField ℚ E).algebraMap_mem 2
      exact div_mem (sub_mem hγ_mem (one_mem _)) h2
  -- Step 7: Assemble the chain. The `letI`s pin the canonical IntermediateField
  -- algebra, avoiding a diamond with `DivisionRing.toRatAlgebra`.
  letI : Algebra ℚ ↥(ℚ⟮γ⟯ : IntermediateField ℚ E) :=
    (ℚ⟮γ⟯ : IntermediateField ℚ E).algebra'
  letI : Algebra ℚ ↥(ℚ⟮β⟯ : IntermediateField ℚ E) :=
    (ℚ⟮β⟯ : IntermediateField ℚ E).algebra'
  have r1 := (AdjoinRoot.algEquivOfEq ℚ (X ^ 2 + 7) (minpoly ℚ γ) h_minpoly_eq.symm).toRingEquiv
  have r2 := (IntermediateField.adjoinRootEquivAdjoin ℚ hγ_int).toRingEquiv
  have r3 := (IntermediateField.equivOfEq hfields).toRingEquiv
  exact ⟨((r1.trans r2).trans r3).symm⟩
