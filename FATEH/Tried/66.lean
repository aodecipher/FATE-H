import Mathlib

open Polynomial IntermediateField

/-- For `n ≥ 3`, `2 * n < 2 ^ n`. -/
private lemma two_mul_lt_two_pow_of_three_le {n : ℕ} (hn : 3 ≤ n) : 2 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have h2k : 2 ≤ 2 ^ k :=
      calc 2 ≤ 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega

/--
Prove that, if $n \geq 3$, then $x^{2^n}+x+1$ is \emph{reducible} in $\mathbb{F}_2$.
-/
theorem not_irreducible_X_pow_two_pow_add_X_add_C_one {n : ℕ} (hn : n ≥ 3) :
    ¬ Irreducible (X ^ 2 ^ n + X + C 1 : (ZMod 2)[X]) := by
  intro hirr
  set f : (ZMod 2)[X] := X ^ 2 ^ n + X + C 1 with hf_def
  have hpow : 2 ^ n ≥ 8 := by
    calc 2 ^ n ≥ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn
    _ = 8 := by norm_num
  have hdeg_X_pow : (X ^ 2 ^ n : (ZMod 2)[X]).natDegree = 2 ^ n := natDegree_X_pow _
  have hdeg_X_add_C : (X + C 1 : (ZMod 2)[X]).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_X]
  have hdeg_lt_nat : (X + C 1 : (ZMod 2)[X]).natDegree <
      (X ^ 2 ^ n : (ZMod 2)[X]).natDegree := by
    rw [hdeg_X_pow, hdeg_X_add_C]; omega
  have hX_add_C_ne : (X + C 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [hdeg_X_add_C] at this; simp at this
  have hX_pow_ne : (X ^ 2 ^ n : (ZMod 2)[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hdeg_lt : (X + C 1 : (ZMod 2)[X]).degree < (X ^ 2 ^ n : (ZMod 2)[X]).degree := by
    rw [degree_eq_natDegree hX_add_C_ne, degree_eq_natDegree hX_pow_ne]
    exact_mod_cast hdeg_lt_nat
  have hf_alt : f = X ^ 2 ^ n + (X + C 1) := by show _ = _; rw [hf_def]; ring
  have hf_natDeg : f.natDegree = 2 ^ n := by
    rw [hf_alt, natDegree_add_eq_left_of_natDegree_lt hdeg_lt_nat, hdeg_X_pow]
  have hX_pow_monic : (X ^ 2 ^ n : (ZMod 2)[X]).Monic := monic_X_pow _
  have hf_monic : f.Monic := by rw [hf_alt]; exact hX_pow_monic.add_of_left hdeg_lt
  haveI : CharP f.SplittingField 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) f.SplittingField).injective 2
  have hfne : f ≠ 0 := hf_monic.ne_zero
  have hf_deg_pos : 0 < f.natDegree := by rw [hf_natDeg]; positivity
  have hmap_natDeg : (f.map (algebraMap (ZMod 2) f.SplittingField)).natDegree = 2 ^ n := by
    rw [natDegree_map, hf_natDeg]
  have hmap_ne : (f.map (algebraMap (ZMod 2) f.SplittingField)) ≠ 0 := by
    intro h; have hh := congrArg natDegree h
    rw [hmap_natDeg] at hh
    exact absurd hh (by positivity)
  have hmap_deg_ne : (f.map (algebraMap (ZMod 2) f.SplittingField)).degree ≠ 0 := by
    rw [degree_eq_natDegree hmap_ne, hmap_natDeg]
    intro h
    have h0 : (2 : ℕ) ^ n = 0 := by exact_mod_cast h
    exact absurd h0 (by positivity)
  obtain ⟨β, hβ⟩ := Polynomial.Splits.exists_eval_eq_zero
    (SplittingField.splits f) hmap_deg_ne
  have h_aeval : aeval β f = 0 := by rw [aeval_def, ← eval_map]; exact hβ
  have h_eq1 : β ^ 2 ^ n + β + 1 = 0 := by
    have hh : aeval β (X ^ 2 ^ n + X + C 1 : (ZMod 2)[X]) = 0 := h_aeval
    simpa [aeval_def, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C, map_one] using hh
  have hchar2 : (2 : f.SplittingField) = 0 := by
    have h := (CharP.cast_eq_zero f.SplittingField 2); exact_mod_cast h
  have h_pow_n : β ^ 2 ^ n = β + 1 := by linear_combination h_eq1 - hchar2 * (β + 1)
  have h_pow_2n : β ^ 2 ^ (2 * n) = β := by
    have hpow_split : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [hpow_split, pow_mul, h_pow_n,
        add_pow_char_pow (R := f.SplittingField) (p := 2) (n := n) β 1, one_pow, h_pow_n]
    linear_combination hchar2
  have hβ_int : IsIntegral (ZMod 2) β := ⟨f, hf_monic, h_aeval⟩
  have hmin : minpoly (ZMod 2) β = f :=
    (minpoly.eq_of_irreducible_of_monic hirr h_aeval hf_monic).symm
  set g : (ZMod 2)[X] := X ^ 2 ^ (2 * n) - X with hg_def
  have h_g_aeval : aeval β g = 0 := by
    have hh : aeval β (X ^ 2 ^ (2 * n) - X : (ZMod 2)[X]) = β ^ 2 ^ (2 * n) - β := by
      simp [aeval_def, eval₂_sub, eval₂_X_pow, eval₂_X]
    rw [hg_def, hh, h_pow_2n, sub_self]
  have hf_dvd_g : f ∣ g := by rw [← hmin]; exact minpoly.dvd _ _ h_g_aeval
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let GF : Type := GaloisField 2 (2 * n)
  have h2n_ne : 2 * n ≠ 0 := by omega
  have hg_map_ne : (g.map (algebraMap (ZMod 2) GF)) ≠ 0 := by
    rw [hg_def, Polynomial.map_sub, Polynomial.map_pow, map_X]
    exact FiniteField.X_pow_card_pow_sub_X_ne_zero GF h2n_ne (by norm_num : 1 < 2)
  have hg_split_gf : (g.map (algebraMap (ZMod 2) GF)).Splits := by
    have inst : IsSplittingField (ZMod 2) GF (X ^ 2 ^ (2 * n) - X) := inferInstance
    rw [hg_def]
    exact inst.splits
  have hf_dvd_g_map : f.map (algebraMap (ZMod 2) GF) ∣ g.map (algebraMap (ZMod 2) GF) :=
    map_dvd _ hf_dvd_g
  have hf_map_split : (f.map (algebraMap (ZMod 2) GF)).Splits :=
    hg_split_gf.of_dvd hg_map_ne hf_dvd_g_map
  have hf_map_natDeg_GF : (f.map (algebraMap (ZMod 2) GF)).natDegree = 2 ^ n := by
    rw [natDegree_map, hf_natDeg]
  have hf_map_ne_GF : (f.map (algebraMap (ZMod 2) GF)) ≠ 0 := by
    intro h; have hh := congrArg natDegree h
    rw [hf_map_natDeg_GF] at hh
    exact absurd hh (by positivity)
  have hf_map_deg_ne_GF : (f.map (algebraMap (ZMod 2) GF)).degree ≠ 0 := by
    rw [degree_eq_natDegree hf_map_ne_GF, hf_map_natDeg_GF]
    intro h
    have h0 : (2 : ℕ) ^ n = 0 := by exact_mod_cast h
    exact absurd h0 (by positivity)
  obtain ⟨α, hα⟩ := hf_map_split.exists_eval_eq_zero hf_map_deg_ne_GF
  have hα_aeval : aeval α f = 0 := by rw [aeval_def, ← eval_map]; exact hα
  have hα_int : IsIntegral (ZMod 2) α := ⟨f, hf_monic, hα_aeval⟩
  have hα_min : minpoly (ZMod 2) α = f :=
    (minpoly.eq_of_irreducible_of_monic hirr hα_aeval hf_monic).symm
  let S : IntermediateField (ZMod 2) GF := (ZMod 2)⟮α⟯
  have h_finrank_α : Module.finrank (ZMod 2) S = 2 ^ n := by
    show Module.finrank (ZMod 2) ((ZMod 2)⟮α⟯ : IntermediateField (ZMod 2) GF) = _
    rw [IntermediateField.adjoin.finrank hα_int, hα_min, hf_natDeg]
  have h_finrank_GF : Module.finrank (ZMod 2) GF = 2 * n :=
    GaloisField.finrank 2 h2n_ne
  have h_le : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) GF :=
    S.toSubalgebra.toSubmodule.finrank_le
  rw [h_finrank_α, h_finrank_GF] at h_le
  have hlt : 2 * n < 2 ^ n := two_mul_lt_two_pow_of_three_le hn
  omega
