import Mathlib

open IntermediateField RatFunc

/--
Let $\mathbb{F}_4$ be the field with $4$ elements, $t$ a transcendental over $\mathbb{F}_4$,
and $F =\mathbb{F}_4(t^4 + t)$ and $K =\mathbb{F}_4(t)$. Show that $K$ is Galois over $F$.
-/
theorem isGalois_galoisField_adjoin_X_pow_four_add_X :
    IsGalois (GaloisField 2 2)⟮(X ^ 4 + X : RatFunc (GaloisField 2 2))⟯
    (RatFunc (GaloisField 2 2)) := by
  set K := RatFunc (GaloisField 2 2) with hK_def
  set α : K := RatFunc.X ^ 4 + RatFunc.X with hα_def
  set F := (GaloisField 2 2)⟮α⟯ with hF_def
  haveI : CharP K 2 := RatFunc.instCharP
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : CharP (Polynomial K) 2 := Polynomial.instCharP 2
  haveI : CharP (↥F) 2 := RingHom.charP (algebraMap (↥F) K) (RingHom.injective _) 2
  haveI : CharP (Polynomial (↥F)) 2 := Polynomial.instCharP 2
  have hα_F : α ∈ F := IntermediateField.mem_adjoin_simple_self _ α
  let αF : F := ⟨α, hα_F⟩
  -- The polynomial p(T) = T^4 + T - α in F[T]
  let p : Polynomial F := Polynomial.X ^ 4 + Polynomial.X - Polynomial.C αF
  have hp_map : p.map (algebraMap F K) =
      Polynomial.X ^ 4 + Polynomial.X - Polynomial.C α := by
    simp [p, αF]
  -- p is separable: in characteristic p with p ∣ n, C a · X^n + C b · X + C c is separable when b is a unit
  have hp_sep : p.Separable := by
    have hp_eq : p = Polynomial.C 1 * Polynomial.X ^ 4 +
                     Polynomial.C 1 * Polynomial.X + Polynomial.C (-αF) := by
      simp [p]; ring
    rw [hp_eq]
    refine Polynomial.separable_C_mul_X_pow_add_C_mul_X_add_C' 2 4 1 1 (-αF) ?_ isUnit_one
    decide
  -- p splits over K via the substitution (T - X) into S^4 - S, which splits over F_4
  have hsplits : (p.map (algebraMap F K)).Splits := by
    rw [hp_map]
    have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by norm_num)
    haveI : Finite (GaloisField 2 2) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
    haveI : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    have hcard' : Fintype.card (GaloisField 2 2) = 4 := by
      rw [← Nat.card_eq_fintype_card]; exact hcard
    have hsplit_F4 : (Polynomial.X ^ 4 - Polynomial.X : Polynomial (GaloisField 2 2)).Splits := by
      rw [show (4 : ℕ) = Fintype.card (GaloisField 2 2) from hcard'.symm]
      rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
          FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]
      simp
    have hsplit_K : ((Polynomial.X ^ 4 - Polynomial.X : Polynomial (GaloisField 2 2)).map
        (algebraMap (GaloisField 2 2) K)).Splits := hsplit_F4.map _
    have hmap_eq : (Polynomial.X ^ 4 - Polynomial.X : Polynomial (GaloisField 2 2)).map
        (algebraMap (GaloisField 2 2) K) = (Polynomial.X ^ 4 - Polynomial.X : Polynomial K) := by
      simp
    rw [hmap_eq] at hsplit_K
    have hdeg_le : (Polynomial.X - Polynomial.C RatFunc.X : Polynomial K).degree ≤ 1 := by
      rw [Polynomial.degree_X_sub_C]
    have hcomp_split : ((Polynomial.X ^ 4 - Polynomial.X : Polynomial K).comp
        (Polynomial.X - Polynomial.C RatFunc.X)).Splits :=
      hsplit_K.comp_of_degree_le_one hdeg_le
    -- Identity: (T - C X)^4 - (T - C X) = T^4 + T - C(X^4 + X) in characteristic 2
    have hcomp_eq : (Polynomial.X ^ 4 - Polynomial.X : Polynomial K).comp
        (Polynomial.X - Polynomial.C RatFunc.X) =
        Polynomial.X ^ 4 + Polynomial.X - Polynomial.C (RatFunc.X ^ 4 + RatFunc.X) := by
      simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp]
      have hFrob : (Polynomial.X - Polynomial.C RatFunc.X : Polynomial K) ^ 4 =
                   Polynomial.X ^ 4 + Polynomial.C (RatFunc.X ^ 4) := by
        rw [show (Polynomial.X - Polynomial.C RatFunc.X : Polynomial K) =
             Polynomial.X + (-Polynomial.C RatFunc.X) by ring]
        have := @add_pow_char_pow (Polynomial K) _ Polynomial.X (-Polynomial.C RatFunc.X) 2 2 _ _
        rw [show (2 ^ 2 : ℕ) = 4 from rfl] at this
        rw [this]
        have hneg : (-Polynomial.C RatFunc.X : Polynomial K) ^ 4 = Polynomial.C (RatFunc.X ^ 4) := by
          rw [neg_pow, Polynomial.C_pow]; ring
        rw [hneg]
      rw [hFrob, Polynomial.C_add]
      have h2P : (2 : Polynomial K) = 0 := CharP.cast_eq_zero (Polynomial K) 2
      linear_combination Polynomial.C (RatFunc.X ^ 4) * h2P - Polynomial.X * h2P
                          + Polynomial.C RatFunc.X * h2P
    rw [hcomp_eq] at hcomp_split
    exact hcomp_split
  -- Adjoin of root set is top: X is a root, K = F(X)
  have hadjoin : Algebra.adjoin F (p.rootSet K) = ⊤ := by
    have hX_root : RatFunc.X ∈ (p : Polynomial F).rootSet K := by
      rw [Polynomial.mem_rootSet]
      refine ⟨?_, ?_⟩
      · intro h
        have hdeg : p.natDegree = 4 := by
          show (Polynomial.X ^ 4 + Polynomial.X - Polynomial.C αF : Polynomial F).natDegree = 4
          compute_degree!
        rw [h] at hdeg; simp at hdeg
      · show (p : Polynomial F).aeval (RatFunc.X : K) = 0
        rw [Polynomial.aeval_def]
        simp [p, αF]
        show (RatFunc.X : K) ^ 4 + RatFunc.X - α = 0
        show (RatFunc.X : K) ^ 4 + RatFunc.X - (RatFunc.X ^ 4 + RatFunc.X) = 0
        ring
    have hsub : Algebra.adjoin (↥F) {(RatFunc.X : K)} ≤ Algebra.adjoin (↥F) (p.rootSet K) :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hX_root)
    suffices h : Algebra.adjoin (↥F) {(RatFunc.X : K)} = ⊤ by
      rw [eq_top_iff, ← h]; exact hsub
    have hX_alg : IsAlgebraic (↥F) (RatFunc.X : K) := by
      refine ⟨p, ?_, ?_⟩
      · intro h
        have : p.natDegree = 4 := by
          show (Polynomial.X ^ 4 + Polynomial.X - Polynomial.C αF : Polynomial F).natDegree = 4
          compute_degree!
        rw [h] at this; simp at this
      · show (p : Polynomial F).aeval (RatFunc.X : K) = 0
        rw [Polynomial.aeval_def]
        simp [p, αF]
        show (RatFunc.X : K) ^ 4 + RatFunc.X - α = 0
        show (RatFunc.X : K) ^ 4 + RatFunc.X - (RatFunc.X ^ 4 + RatFunc.X) = 0
        ring
    rw [← IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hX_alg]
    rw [← restrictScalars_eq_top_iff (K := GaloisField 2 2), restrictScalars_adjoin, eq_top_iff]
    -- (F_4)⟮RatFunc.X⟯ = ⊤ in RatFunc F_4 since every g equals num(g)/denom(g) (Lüroth-style)
    have hbase : (GaloisField 2 2)⟮(RatFunc.X : K)⟯ = ⊤ := by
      refine eq_top_iff.mpr (fun g _ => ?_)
      rw [IntermediateField.mem_adjoin_simple_iff]
      exact ⟨g.num, g.denom, by simp⟩
    exact le_trans (le_of_eq hbase.symm) (IntermediateField.adjoin.mono _ _ _ (by simp))
  haveI : Polynomial.IsSplittingField F K p := ⟨hsplits, hadjoin⟩
  exact IsGalois.of_separable_splitting_field hp_sep
