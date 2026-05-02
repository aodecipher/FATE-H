import Mathlib

open scoped TrivSqZeroExt

namespace FATEH100

/-- The base type used for the witness: countable-dimensional ℚ-vector space. -/
private abbrev M : Type := ℕ →₀ ℚ

/-- Witness ring: trivial square-zero extension of ℚ by `M`. -/
private abbrev R : Type := TrivSqZeroExt ℚ M

/-- Projection ring hom `R →+* ℚ` taking the first coordinate. -/
private noncomputable abbrev fHom : R →+* ℚ :=
  (TrivSqZeroExt.fstHom (R := ℚ) (S := ℚ) (M := M)).toRingHom

private lemma fHom_surjective : Function.Surjective (fHom) :=
  TrivSqZeroExt.fst_surjective

private lemma fHom_apply (x : R) : fHom x = x.fst := rfl

/-- The kernel of `fHom` consists of nilpotent elements. -/
private lemma ker_le_nilradical : RingHom.ker fHom ≤ nilradical R := by
  intro x hx
  rw [mem_nilradical]
  have hxfst : x.fst = 0 := hx
  refine ⟨2, ?_⟩
  have hx_eq : x = TrivSqZeroExt.inr x.snd := by
    apply TrivSqZeroExt.ext
    · simp [hxfst]
    · rfl
  rw [sq, hx_eq, TrivSqZeroExt.inr_mul_inr]

private lemma finite_primeSpectrum_R : Finite (PrimeSpectrum R) := by
  have hQfin : Finite (PrimeSpectrum ℚ) := inferInstance
  have e : R ⧸ RingHom.ker fHom ≃+* ℚ :=
    fHom.quotientKerEquivOfSurjective fHom_surjective
  have eSpec : PrimeSpectrum (R ⧸ RingHom.ker fHom) ≃ PrimeSpectrum ℚ :=
    (PrimeSpectrum.comapEquiv e).toEquiv
  have h1 : Finite (PrimeSpectrum (R ⧸ RingHom.ker fHom)) :=
    Finite.of_equiv _ eSpec.symm
  exact Finite.of_equiv _ (Equiv.ofBijective _
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical ker_le_nilradical))

private lemma not_isNoetherianRing_R : ¬ IsNoetherianRing R := by
  classical
  intro hNoeth
  have hJ : (RingHom.ker fHom).FG := Ideal.fg_of_isNoetherianRing _
  obtain ⟨S, hS⟩ := hJ
  have hSker : ∀ s ∈ S, (s : R).fst = 0 := by
    intro s hs
    have hsmem : s ∈ RingHom.ker fHom := hS ▸ Ideal.subset_span hs
    exact hsmem
  let T : Finset ℕ := S.biUnion (fun s => (TrivSqZeroExt.snd s).support)
  let n : ℕ := T.sup id + 1
  have hn : n ∉ T := fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
  -- The element `inr (single n 1)` lies in the kernel and hence in `Ideal.span S`.
  have he_in_span :
      (TrivSqZeroExt.inr (Finsupp.single n (1 : ℚ)) : R) ∈ Ideal.span (S : Set R) := by
    rw [hS]
    show fHom _ = 0
    simp
  -- Decompose using mem_span_set.
  obtain ⟨c, hcS, hcsum⟩ := Submodule.mem_span_set.mp he_in_span
  -- Define the ℚ-submodule of `M` spanned by the second coordinates of generators in `S`.
  let N : Submodule ℚ M :=
    Submodule.span ℚ ((fun s : R => s.snd) '' (S : Set R))
  have key : ∀ x : R, x ∈ Ideal.span (S : Set R) → x.snd ∈ N := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ => y.snd ∈ N) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span (Set.mem_image_of_mem _ hy)
    · simp [N]
    · intro y z _ _ hy hz
      simp only [TrivSqZeroExt.snd_add]
      exact Submodule.add_mem _ hy hz
    · intro a y hyspan hy
      have hyfst : y.fst = 0 := by
        have hsub : Ideal.span (S : Set R) ≤ RingHom.ker fHom := by
          refine Ideal.span_le.mpr ?_
          intro s hs
          show fHom s = 0
          exact hSker s hs
        exact hsub hyspan
      have h_eq : (a • y : R).snd = a.fst • y.snd := by
        show (a * y).snd = a.fst • y.snd
        rw [TrivSqZeroExt.snd_mul, hyfst]
        simp
      rw [h_eq]
      exact Submodule.smul_mem _ _ hy
  -- Apply `key` to our specific element.
  have h_in_N : (TrivSqZeroExt.inr (Finsupp.single n (1 : ℚ)) : R).snd ∈ N := by
    apply key
    rw [hS]
    show fHom _ = 0
    simp
  -- The snd is `Finsupp.single n 1`.
  have h_snd_eq : (TrivSqZeroExt.inr (Finsupp.single n (1 : ℚ)) : R).snd =
      Finsupp.single n (1 : ℚ) := rfl
  rw [h_snd_eq] at h_in_N
  -- Now `Finsupp.single n 1 ∈ N`. Evaluate at `n`.
  -- Every element of `N` has `n`-th coordinate 0 because `n ∉ T`.
  have h_eval_zero : ∀ m ∈ N, m n = 0 := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, hys⟩ := hy
      rw [← hys]
      apply Finsupp.notMem_support_iff.mp
      intro hns
      apply hn
      exact Finset.mem_biUnion.mpr ⟨s, hs, hns⟩
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul a y _ hy => simp [hy]
  have h_one_zero : (Finsupp.single n (1 : ℚ)) n = 0 := h_eval_zero _ h_in_N
  simp at h_one_zero

end FATEH100

/--
There exists a commutative ring with finite prime spectrum but is not Noetherian.
-/
theorem exists_finite_primeSpectrum_not_isNoetherianRing :
    ∃ (R : Type) (_ : CommRing R), Finite (PrimeSpectrum R) ∧ ¬ IsNoetherianRing R := by
  refine ⟨FATEH100.R, inferInstance, FATEH100.finite_primeSpectrum_R,
    FATEH100.not_isNoetherianRing_R⟩
