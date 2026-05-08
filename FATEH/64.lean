import Mathlib

open Polynomial

attribute [local instance] Polynomial.algebra

/--
Let $K$ be a finite extension of a field $F$, and let $f(x) \in K[x]$. Prove that there exists a
nonzero polynomial $g(x) \in K[x]$ such that $f(x)g(x) \in F[x]$.
-/
theorem exists_mul_eq_map_algebraMap {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (f : K[X]) : ∃ g ≠ 0, ∃ h : F[X], f * g = h.map (algebraMap F K) := by
  by_cases hf : f = 0
  · exact ⟨1, one_ne_zero, 0, by simp [hf]⟩
  haveI : Algebra.IsIntegral F K := Algebra.IsIntegral.of_finite F K
  have hint : IsIntegral (F[X]) f := Algebra.IsIntegral.isIntegral f
  suffices H : ∀ n (p : (F[X])[X]), p.Monic → p.natDegree = n → (aeval f) p = 0 →
      ∃ g ≠ 0, ∃ h : F[X], f * g = h.map (algebraMap F K) by
    obtain ⟨p, hpm, hpa⟩ := hint
    exact H _ p hpm rfl hpa
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpm hpn hpa
    have decomp : (aeval f) p =
        (p.coeff 0).map (algebraMap F K) + (aeval f) p.divX * f := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add p]
      simp [map_add, map_mul, aeval_X, aeval_C, Polynomial.algebraMap_def, add_comm]
    by_cases hc0 : p.coeff 0 = 0
    · rw [hc0, Polynomial.map_zero, zero_add] at decomp
      rw [decomp] at hpa
      have hdivX_aev : (aeval f) p.divX = 0 := by
        rcases mul_eq_zero.mp hpa with h | h
        · exact h
        · exact absurd h hf
      have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exfalso
          have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hpn
          rw [hc0, map_zero] at hpC
          exact hpm.ne_zero hpC
        · exact hn
      have hdivX_mon : p.divX.Monic := by
        unfold Polynomial.Monic
        rw [Polynomial.leadingCoeff, Polynomial.coeff_divX,
            Polynomial.natDegree_divX_eq_natDegree_tsub_one,
            Nat.sub_add_cancel (by rw [hpn]; exact hn_pos)]
        exact hpm
      have hdeg : p.divX.natDegree < n := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hpn]; omega
      exact ih _ hdeg p.divX hdivX_mon rfl hdivX_aev
    · rw [decomp] at hpa
      refine ⟨-(aeval f) p.divX, ?_, p.coeff 0, ?_⟩
      · intro hg
        have hmap_ne : (p.coeff 0).map (algebraMap F K) ≠ 0 := by
          rw [Polynomial.map_ne_zero_iff (RingHom.injective _)]
          exact hc0
        have hg' : (aeval f) p.divX = 0 := neg_eq_zero.mp hg
        rw [hg', zero_mul, add_zero] at hpa
        exact hmap_ne hpa
      · linear_combination -hpa
