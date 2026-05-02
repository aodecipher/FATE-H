import Mathlib

/--
Let $G$ be a group of order $3825$. Prove that if $H$ is a normal subgroup of order $17$ in $G$,
then $H \leq Z(G)$.
-/
theorem le_center_of_card_eq_17_of_card_eq_3825 {G : Type} [Group G] (h : Nat.card G = 3825)
    (H : Subgroup G) [H.Normal] (hH : Nat.card H = 17) : H ≤ Subgroup.center G := by
  -- The conjugation map G →* MulAut H factors through G / centralizer(H).
  -- |MulAut H| = φ(17) = 16 since H is cyclic of prime order 17.
  -- Since gcd(|G|, |MulAut H|) = gcd(3825, 16) = 1, the map is trivial,
  -- so every g ∈ G centralizes H, hence H ≤ Z(G).
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  haveI : Finite H := Nat.finite_of_card_ne_zero (by simp [hH])
  haveI : IsCyclic H := isCyclic_of_prime_card hH
  have hAut : Nat.card (MulAut H) = 16 := by
    rw [IsCyclic.card_mulAut, hH]; rfl
  haveI : Finite G := Nat.finite_of_card_ne_zero (by simp [h])
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  have hkey : MulAut.conjNormal (H := H) g = 1 := by
    have h1 : orderOf (MulAut.conjNormal (H := H) g) ∣ orderOf g :=
      orderOf_map_dvd _ g
    have h2 : orderOf g ∣ Nat.card G := orderOf_dvd_natCard g
    have h3 : orderOf (MulAut.conjNormal (H := H) g) ∣ Nat.card (MulAut H) :=
      orderOf_dvd_natCard _
    have hcop : Nat.Coprime (Nat.card G) (Nat.card (MulAut H)) := by
      rw [h, hAut]; decide
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes hcop (h1.trans h2) h3)
  have hfix : (MulAut.conjNormal g) (⟨x, hx⟩ : H) = ⟨x, hx⟩ := by
    rw [hkey]; rfl
  have hconj : g * x * g⁻¹ = x := by
    have hA := MulAut.conjNormal_apply (H := H) g ⟨x, hx⟩
    rw [hfix] at hA
    exact hA.symm
  exact mul_inv_eq_iff_eq_mul.mp hconj
