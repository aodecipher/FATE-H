import Mathlib

/--
Prove that if $H$ is a subgroup of $G$ of index $n$, then there is a normal subgroup $K$ of $G$
such that $K\leq H$ and $[G:K]\leq n!$
-/
theorem subgroup_normal_index_le_factorial {G : Type} [Group G] {n : ℕ} (hn : n ≠ 0)
    (H : Subgroup G) (hH : H.index = n) :
    ∃ K : Subgroup G, K.Normal ∧ K ≤ H ∧ K.index ≠ 0 ∧ K.index ≤ n.factorial := by
  have hidx : H.index ≠ 0 := hH ▸ hn
  have hfin : Finite (G ⧸ H) := Subgroup.index_ne_zero_iff_finite.mp hidx
  have hdvd : H.normalCore.index ∣ n.factorial := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, ← hH,
        Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ H)).range
  have hfact_pos : 0 < n.factorial := Nat.factorial_pos n
  refine ⟨H.normalCore, H.normalCore_normal, H.normalCore_le,
    ne_zero_of_dvd_ne_zero hfact_pos.ne' hdvd, Nat.le_of_dvd hfact_pos hdvd⟩
