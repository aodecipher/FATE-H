import Mathlib

open Polynomial

/--
Let $F$ be a field with $\mathbb{Q} \subseteq F \subseteq \mathbb{C}$, where $F/\mathbb{Q}$ is a
finite \emph{abelian} Galois extension. Let $\alpha \in F$ and let $f(x) \in \mathbb{Q}[x]$ be its
minimal monic polynomial. Assume that $|\alpha| =1$. Prove that $|\beta| = 1$ for every complex
root $\beta$ of $f(x)$.
-/
theorem norm_eq_one_of_mem_rootSet (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    (h : ∀ f g : F ≃ₐ[ℚ] F, f * g = g * f) (α : F) (f : ℚ[X])
    (h_min : f = minpoly ℚ α) (ha : ‖α‖ = 1)
    (β : ℂ) (hb : β ∈ f.rootSet ℂ) : ‖β‖ = 1 := by
  have hα_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral _
  have hα_alg : IsAlgebraic ℚ α := hα_int.isAlgebraic
  -- Step 1: β lies in F as a complex number, since F/ℚ is normal and α ∈ F.
  have hβ_in_F : β ∈ (F : Set ℂ) := by
    have h_split_F : (Polynomial.map (algebraMap ℚ ↥F) f).Splits := by
      rw [h_min]; exact Normal.splits' α
    have h_split_C : (Polynomial.map (algebraMap ℚ ℂ) f).Splits := IsAlgClosed.splits _
    rw [IntermediateField.splits_iff_mem h_split_C] at h_split_F
    exact h_split_F β hb
  let b : F := ⟨β, hβ_in_F⟩
  have hb_eq : (b : ℂ) = β := rfl
  -- aeval commutes with the inclusion ↥F ↪ ℂ
  have aeval_coe : ∀ (x : F) (g : ℚ[X]),
      (algebraMap ↥F ℂ) ((Polynomial.aeval x) g) = (Polynomial.aeval ((x : ℂ))) g :=
    fun x g => (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ↥F ℂ) x g).symm
  -- Step 2: pick σ ∈ Gal(F/ℚ) with σ α = b.
  have hbf : (Polynomial.aeval b) f = 0 := by
    apply (algebraMap ↥F ℂ).injective
    rw [aeval_coe, hb_eq, map_zero]
    exact (Polynomial.mem_rootSet.mp hb).2
  obtain ⟨σ, hσ⟩ : ∃ σ : F ≃ₐ[ℚ] F, σ α = b := by
    rw [h_min] at hbf
    exact minpoly.exists_algEquiv_of_root' hα_alg hbf
  -- Step 3: complex conjugation restricts to a Galois automorphism c of F (F is normal).
  let c : F ≃ₐ[ℚ] F := AlgEquiv.restrictNormalHom F (Complex.conjAe.restrictScalars ℚ)
  have c_eq : ∀ x : F, ((c x : F) : ℂ) = (starRingEnd ℂ) (x : ℂ) := fun x =>
    AlgEquiv.restrictNormalHom_apply F _ x
  -- Step 4: α * c α = 1 in F, since |α| = 1.
  have hac : α * c α = 1 := by
    apply (algebraMap ↥F ℂ).injective
    show ((α * c α : F) : ℂ) = ((1 : F) : ℂ)
    push_cast
    rw [c_eq]
    have := Complex.mul_conj (α : ℂ)
    rw [Complex.normSq_eq_norm_sq, show ‖(α : ℂ)‖ = 1 from ha] at this
    simpa using this
  -- Step 5: σ commutes with c by abelianness.
  have hcσ : c (σ α) = σ (c α) := by
    have := AlgEquiv.ext_iff.mp (h c σ) α
    simpa [AlgEquiv.mul_apply] using this
  -- Step 6: σ α * c (σ α) = σ (α * c α) = σ 1 = 1 in F.
  have key : σ α * c (σ α) = 1 := by
    rw [hcσ, ← map_mul, hac, map_one]
  -- Step 7: descend to ℂ to get β * conj β = 1, hence ‖β‖² = 1, hence ‖β‖ = 1.
  have hβ_conj : β * (starRingEnd ℂ) β = 1 := by
    have h1 : ((σ α * c (σ α) : F) : ℂ) = 1 := by rw [key]; push_cast; rfl
    push_cast at h1
    rw [c_eq] at h1
    have hσα : ((σ α : F) : ℂ) = β := by rw [hσ]
    rw [hσα] at h1
    exact h1
  have h_norm_sq : ‖β‖^2 = 1 := by
    have := Complex.mul_conj β
    rw [Complex.normSq_eq_norm_sq, hβ_conj] at this
    exact_mod_cast this.symm
  have hb_nonneg : 0 ≤ ‖β‖ := norm_nonneg β
  nlinarith [sq_nonneg (‖β‖ - 1)]
