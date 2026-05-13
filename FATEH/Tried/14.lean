import Mathlib

/--
Let $S$ be any ring and let $n>2$ be an integer.
Propose a proof that if $A$ is any strictly upper triangular matrix in $M_n(S)$, then $A^n = 0$.
(A strictly upper triangular matrix is one whose entries on and below the main diagonal are all
zero.)
-/
theorem pow_eq_zero_of_strictly_upper_triangle {S : Type} [Ring S] (n : ℕ) (hn : 2 < n)
    (A : Matrix (Fin n) (Fin n) S) (hA : ∀ (i : Fin n), ∀ (j : Fin n), i ≥ j → A i j = 0) :
    A ^ n = 0 := by
  suffices h : ∀ k, ∀ (i j : Fin n), (j : ℕ) < (i : ℕ) + k → (A^k) i j = 0 by
    ext i j
    exact h n i j (by have : (j : ℕ) < n := j.isLt; omega)
  intro k
  induction k with
  | zero =>
    intros i j hij
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero] at hij ⊢
    rw [if_neg]
    intro heq
    rw [heq] at hij
    omega
  | succ k ih =>
    intros i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intros l _
    by_cases h : (l : ℕ) ≥ (j : ℕ)
    · have hlj : A l j = 0 := hA l j (by exact_mod_cast h)
      rw [hlj, mul_zero]
    · push_neg at h
      have hil : (l : ℕ) < (i : ℕ) + k := by omega
      have := ih i l hil
      rw [this, zero_mul]
