import Mathlib

/--
Prove that if $K$ is a field of finite degree over $\mathbb{Q}$ and $x_1, \dots, x_n$ are
finitely many elements of $K$, then the subring $\mathbb{Z}[x_1, \dots, x_n]$ they generate over
$\mathbb{Z}$ is not equal to $K$.
-/
private theorem int_jacobson_bot : (⊥ : Ideal ℤ).jacobson = ⊥ := by
  ext x
  rw [Ideal.mem_jacobson_bot, Ideal.mem_bot]
  refine ⟨fun h => ?_, fun hx y => by subst hx; simp⟩
  have h1 := h 1
  have h2 := h 2
  rw [Int.isUnit_iff] at h1 h2
  omega

private instance int_isJacobsonRing : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h; exact int_jacobson_bot
  · haveI : P.IsPrime := hP
    haveI : P.IsMaximal := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem int_adjoin_range_ne_top {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) :
    Algebra.adjoin ℤ (Set.range x) ≠ ⊤ := by
  intro h
  classical
  have hft : Algebra.FiniteType ℤ K := by
    refine ⟨Finset.univ.image x, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact h
  have hfin : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hint : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
  have hinj : Function.Injective (algebraMap ℤ K) := (algebraMap ℤ K).injective_int
  exact Int.not_isField ((Algebra.IsIntegral.isField_iff_isField hinj).mpr (Field.toIsField K))
