import Mathlib

/--
Let $R$ be a ring with $1 \neq 0$. For two elements $a,b \in R$, if $1-ab$ is a unit,
then $1-ba$ is a unit.
-/
theorem isUnit_one_sub_mul {R : Type} [Ring R] [Nontrivial R] {a b : R} (h : IsUnit (1 - a * b)) :
    IsUnit (1 - b * a) := by
  obtain ⟨u, hu⟩ := h
  have hu1 : (1 - a * b) * (↑u⁻¹ : R) = 1 := by rw [← hu]; exact u.mul_inv
  have hu2 : (↑u⁻¹ : R) * (1 - a * b) = 1 := by rw [← hu]; exact u.inv_mul
  have keyR : (↑u⁻¹ : R) - a * b * (↑u⁻¹ : R) = 1 := by
    have eq : (↑u⁻¹ : R) - a * b * (↑u⁻¹ : R) = (1 - a * b) * (↑u⁻¹ : R) := by noncomm_ring
    rw [eq]; exact hu1
  have keyL : (↑u⁻¹ : R) - (↑u⁻¹ : R) * (a * b) = 1 := by
    have eq : (↑u⁻¹ : R) - (↑u⁻¹ : R) * (a * b) = (↑u⁻¹ : R) * (1 - a * b) := by noncomm_ring
    rw [eq]; exact hu2
  refine ⟨⟨1 - b * a, 1 + b * (↑u⁻¹ : R) * a, ?_, ?_⟩, rfl⟩
  · have h1 : (1 - b * a) * (1 + b * (↑u⁻¹ : R) * a) =
        1 + b * ((↑u⁻¹ : R) - a * b * (↑u⁻¹ : R)) * a - b * a := by noncomm_ring
    rw [h1, keyR]; noncomm_ring
  · have h1 : (1 + b * (↑u⁻¹ : R) * a) * (1 - b * a) =
        1 + b * ((↑u⁻¹ : R) - (↑u⁻¹ : R) * (a * b)) * a - b * a := by noncomm_ring
    rw [h1, keyL]; noncomm_ring
