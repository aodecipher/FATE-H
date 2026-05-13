import Mathlib

/--
Prove that every field automorphism of $\mathbb{R}$ that fixes $\mathbb{Q}$ is trivial.
-/
theorem real_algEquiv_eq_one (f : ℝ ≃ₐ[ℚ] ℝ) : f = 1 := by
  -- Every ring endomorphism of ℝ is the identity (Real.RingHom.unique).
  ext x
  exact RingHom.congr_fun (Subsingleton.elim f.toRingHom (RingHom.id ℝ)) x
