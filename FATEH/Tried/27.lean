import Mathlib

/--
Let $F$ be a field contained in the ring of $n \times n$ matrices over $\mathbb{Q}$.
Prove that $[F:\mathbb{Q}] \leq n$.
-/
theorem rank_le_of_subalgebra_matrix {n : ℕ} (F : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℚ))
    (h : IsField F) : Module.rank ℚ F ≤ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    obtain ⟨x, y, hxy⟩ := h.exists_pair_ne
    exact absurd (Subtype.ext (Matrix.ext (fun i _ => i.elim0)) : x = y) hxy
  · -- n ≥ 1: build a Q-linear injection F → (Fin n → ℚ) via x ↦ x.val *ᵥ e₀
    let i₀ : Fin n := ⟨0, hn⟩
    let v : Fin n → ℚ := Pi.single i₀ 1
    have hv : v i₀ = 1 := Pi.single_eq_same _ _
    let φ : F →ₗ[ℚ] (Fin n → ℚ) :=
      { toFun := fun x => x.1.mulVec v
        map_add' := fun x y => by
          show ((x + y).1 : Matrix _ _ _).mulVec v = x.1.mulVec v + y.1.mulVec v
          rw [Subalgebra.coe_add, Matrix.add_mulVec]
        map_smul' := fun c x => by
          show ((c • x).1 : Matrix _ _ _).mulVec v = c • x.1.mulVec v
          rw [Subalgebra.coe_smul, Matrix.smul_mulVec] }
    have hφ : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      obtain ⟨y, hy⟩ := h.mul_inv_cancel hx0
      have hyx : y * x = 1 := by rw [h.mul_comm]; exact hy
      have h1 : (1 : Matrix (Fin n) (Fin n) ℚ) = (y.1 * x.1) := by
        have : ((y * x : F) : Matrix (Fin n) (Fin n) ℚ) = (1 : F) := by rw [hyx]
        simpa using this.symm
      have hzero : (y.1 * x.1).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec]
        change y.1.mulVec (φ x) = 0
        rw [hx, Matrix.mulVec_zero]
      rw [← h1, Matrix.one_mulVec] at hzero
      have : v i₀ = 0 := by rw [hzero]; rfl
      rw [hv] at this
      exact one_ne_zero this
    calc Module.rank ℚ F
        ≤ Module.rank ℚ (Fin n → ℚ) := φ.rank_le_of_injective hφ
      _ = n := rank_fin_fun n
