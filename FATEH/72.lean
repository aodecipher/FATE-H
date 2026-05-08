import Mathlib

/--
Let $A$ be a ring such that for each maximal ideal $\mathfrak{m}$ of $A$, the local ring
$A_{\mathfrak{m}}$ is Noetherian; and for each $x \neq 0$ in $A$, the set of maximal ideals of $A$
which contain $x$ is finite. Show that $A$ is Noetherian.
-/
theorem isNoetherianRing_of_finite_isMaximal_and_mem {A : Type} [CommRing A]
    (h_local : ∀ (m : Ideal A), [m.IsMaximal] → IsNoetherianRing (Localization.AtPrime m))
    (h_finite : ∀ x : A, x ≠ 0 → Set.Finite {m : Ideal A | m.IsMaximal ∧ x ∈ m}) :
    IsNoetherianRing A := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro f
  -- Trivial case: all ideals in chain are zero
  by_cases hzero : ∀ n, f n = ⊥
  · exact ⟨0, fun n _ => (hzero 0).trans (hzero n).symm⟩
  push_neg at hzero
  obtain ⟨k, hk⟩ := hzero
  rw [Submodule.ne_bot_iff] at hk
  obtain ⟨x, hxk, hxne⟩ := hk
  -- S = finitely many maximal ideals containing the nonzero element x
  have hSfin := h_finite x hxne
  set S := hSfin.toFinset with hS_def
  have hSmem : ∀ m : Ideal A, m ∈ S ↔ m.IsMaximal ∧ x ∈ m := fun m => by
    simp [S, Set.Finite.mem_toFinset]
  -- For each m ∈ S, the chain f(n).map alg_m stabilizes (A_m is Noetherian)
  have getStab : ∀ (m : Ideal A) (hmmax : m.IsMaximal) (hmprime : m.IsPrime), m ∈ S →
      ∃ Nm : ℕ, ∀ n ≥ Nm,
        Ideal.map (algebraMap A (Localization.AtPrime m)) (f n) =
        Ideal.map (algebraMap A (Localization.AtPrime m)) (f Nm) := by
    intro m hmmax hmprime _
    haveI := hmprime; haveI := hmmax
    have hNoeth : IsNoetherian (Localization.AtPrime m) (Localization.AtPrime m) :=
      isNoetherianRing_iff.mp (h_local m)
    obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr hNoeth) {
      toFun := fun n => Ideal.map (algebraMap A (Localization.AtPrime m)) (f n)
      monotone' := fun a b hab => Ideal.map_mono (f.monotone hab) }
    exact ⟨N, fun n hn => (hN n hn).symm⟩
  -- Build stab : Ideal A → ℕ mapping each m ∈ S to its stabilization index
  haveI : DecidableEq (Ideal A) := Classical.decEq _
  let stab : Ideal A → ℕ := fun m =>
    if hm : m ∈ S then
      let hmmax : m.IsMaximal := ((hSmem m).mp hm).1
      (getStab m hmmax hmmax.isPrime hm).choose
    else 0
  have stab_spec : ∀ (m : Ideal A) (hmmax : m.IsMaximal) (hmprime : m.IsPrime) (hm : m ∈ S),
      ∀ n ≥ stab m,
        Ideal.map (algebraMap A (Localization.AtPrime m)) (f n) =
        Ideal.map (algebraMap A (Localization.AtPrime m)) (f (stab m)) := by
    intro m hmmax hmprime hm
    simp only [stab, hm, dite_true]
    exact (getStab m hmmax hmmax.isPrime hm).choose_spec
  -- Global stabilization: N = max(k, max over S of stab)
  let N := max k (S.sup stab)
  refine ⟨N, fun n hn => ?_⟩
  -- f N ≤ f n by monotonicity; prove f n ≤ f N by local-global principle
  suffices h : f n ≤ f N from le_antisymm (f.monotone hn) h
  apply Ideal.le_of_localization_maximal
  intro P hPmax
  haveI hPprime : P.IsPrime := hPmax.isPrime
  haveI := hPmax
  by_cases hPS : P ∈ S
  · -- P ∈ S: chain stabilizes at stab P ≤ N, so f(n).map = f(N).map
    have hstabN : stab P ≤ N := (Finset.le_sup (f := stab) hPS).trans (le_max_right _ _)
    rw [stab_spec P hPmax hPprime hPS n (hstabN.trans hn),
        stab_spec P hPmax hPprime hPS N hstabN]
  · -- P ∉ S: x ∉ P, so alg_P(x) is a unit, hence f(N).map alg_P = ⊤
    have hxP : x ∉ P := fun hxP => hPS ((hSmem P).mpr ⟨hPmax, hxP⟩)
    have hxN : x ∈ f N := f.monotone (Nat.le_max_left k _) hxk
    have hxPc : x ∈ P.primeCompl := hxP
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hxN)
      (IsLocalization.map_units (Localization.AtPrime P) ⟨x, hxPc⟩)]
    exact le_top
