import Mathlib

open Module IntermediateField Polynomial

/-- Group-theoretic Sylow argument: a finite group every nontrivial-index subgroup of which has
index divisible by `p` is itself of order a power of `p`. -/
private lemma Sylow_card_pow_p
    {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : ∀ H : Subgroup G, H.index ≠ 1 → p ∣ H.index) :
    ∃ k, Nat.card G = p ^ k := by
  by_cases h1 : Nat.card G = 1
  · exact ⟨0, by simp [h1]⟩
  refine ⟨(Nat.card G).factorization p, ?_⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hPcard : Nat.card P = p ^ (Nat.card G).factorization p := P.card_eq_multiplicity
  have hcoprime : (Nat.card P).Coprime P.toSubgroup.index := P.card_coprime_index
  have hp_dvd_card : p ∣ Nat.card G := by
    have hbot : (⊥ : Subgroup G).index = Nat.card G := Subgroup.index_bot
    have h2 := hG ⊥ (hbot ▸ h1)
    rwa [hbot] at h2
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have ha_pos : 0 < (Nat.card G).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp.out hG_pos.ne' hp_dvd_card
  have hp_dvd_P : p ∣ Nat.card P := hPcard ▸ dvd_pow_self p ha_pos.ne'
  have hidx_one : P.toSubgroup.index = 1 := by
    by_contra hne
    have hpi : p ∣ P.toSubgroup.index := hG _ hne
    have c1 : Nat.Coprime p P.toSubgroup.index := hcoprime.coprime_dvd_left hp_dvd_P
    have c2 : Nat.Coprime p p := c1.coprime_dvd_right hpi
    have hp_eq_one : p = 1 := (Nat.coprime_self _).mp c2
    exact hp.out.one_lt.ne' hp_eq_one
  have hPGcard := P.toSubgroup.card_mul_index
  rw [hidx_one, mul_one] at hPGcard
  exact hPGcard.symm.trans hPcard

/-- The separable case: if every nontrivial finite extension of `F` has degree divisible by `p`,
and `E/F` is finite separable, then `[E:F] = p^k`. -/
private lemma separable_finrank_pow_p
    {F : Type} [Field F] {p : ℕ} [hp : Fact p.Prime]
    (h : ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
        Module.finrank F E ≠ 1 → p ∣ Module.finrank F E)
    (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    ∃ k, Module.finrank F E = p ^ k := by
  let L := SeparableClosure F
  let N := IntermediateField.normalClosure F E L
  let G := ↥N ≃ₐ[F] ↥N
  have hG : ∀ H : Subgroup G, H.index ≠ 1 → p ∣ H.index := by
    intro H hH
    have hKf : Module.finrank F ↥(IntermediateField.fixedField H) = H.index := by
      rw [IntermediateField.finrank_eq_fixingSubgroup_index,
          IntermediateField.fixingSubgroup_fixedField]
    rw [← hKf]
    apply h ↥(IntermediateField.fixedField H)
    rw [hKf]
    exact hH
  obtain ⟨k, hk⟩ := Sylow_card_pow_p hG
  have hGN : Module.finrank F ↥N = Nat.card G := (IsGalois.card_aut_eq_finrank F ↥N).symm
  let φ : E →ₐ[F] L := IsSepClosed.lift
  have hRange : φ.fieldRange ≤ N := le_iSup (fun f : E →ₐ[F] L => f.fieldRange) φ
  have hEq : Module.finrank F E = Module.finrank F ↥φ.fieldRange :=
    (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finrank_eq
  have hDvd : Module.finrank F ↥φ.fieldRange ∣ Module.finrank F ↥N :=
    IntermediateField.finrank_dvd_of_le_right hRange
  rw [hEq]
  rw [hGN, hk] at hDvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp.out).mp hDvd
  exact ⟨j, hj⟩

/-- Under the hypothesis on `F` (every finite nontrivial extension has degree divisible by `p`),
if `p ≠ q` (where `q` is the exponential characteristic of `F`), then `F` is a perfect field. -/
private lemma F_perfectField_of_hyp_neq
    {F : Type} [Field F] {p : ℕ} [hp : Fact p.Prime] {q : ℕ} [hq_chr : ExpChar F q]
    (hpq : p ≠ q)
    (h : ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
        Module.finrank F E ≠ 1 → p ∣ Module.finrank F E) :
    PerfectField F := by
  cases hq_chr with
  | zero => exact PerfectField.ofCharZero
  | prime hq =>
    haveI hqfact : Fact q.Prime := ⟨hq⟩
    haveI : PerfectRing F q := by
      apply PerfectRing.ofSurjective
      intro y
      by_contra hnot
      push_neg at hnot
      have hne : ∀ b : F, b ^ q ≠ y := fun b => hnot b
      have hirr : Irreducible (X ^ q - C y : F[X]) := X_pow_sub_C_irreducible_of_prime hq hne
      haveI : Fact (Irreducible (X ^ q - C y : F[X])) := ⟨hirr⟩
      let K := AdjoinRoot (X ^ q - C y : F[X])
      have hfne : (X ^ q - C y : F[X]) ≠ 0 := hirr.ne_zero
      haveI : FiniteDimensional F K := (AdjoinRoot.powerBasis hfne).finite
      have hKdim : Module.finrank F K = q := by
        rw [PowerBasis.finrank (AdjoinRoot.powerBasis hfne),
            AdjoinRoot.powerBasis_dim]
        exact Polynomial.natDegree_X_pow_sub_C
      have hq_ne_one : (q : ℕ) ≠ 1 := hq.one_lt.ne'
      have hpd : p ∣ Module.finrank F K := h K (by rw [hKdim]; exact hq_ne_one)
      rw [hKdim] at hpd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hpd)
    exact PerfectRing.toPerfectField F q

/--
Let $p$ be a prime integer. Suppose that the degree of every finite extension of a field $F$
 is divisible by $p$. Prove that the degree of every finite extension of $F$ is a power of $p$.
-/
theorem exists_finrank_eq_pow_of_dvd_finrank {F : Type} [Field F] (p : ℕ) [Fact (Nat.Prime p)]
    (h : ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
    Module.finrank F E ≠ 1 → p ∣ Module.finrank F E)
    (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] :
    ∃ k, Module.finrank F E = p ^ k := by
  obtain ⟨q, hq_chr⟩ := ExpChar.exists F
  haveI : ExpChar F q := hq_chr
  obtain ⟨t, ht⟩ := finInsepDegree_eq_pow F E q
  obtain ⟨a, ha⟩ := separable_finrank_pow_p (h := h) ↥(separableClosure F E)
  have hMul : Module.finrank F E
      = Module.finrank F ↥(separableClosure F E) * Field.finInsepDegree F E :=
    (Module.finrank_mul_finrank F (↥(separableClosure F E)) E).symm
  by_cases hpq : p = q
  · -- p = q: finrank F E = p^a * p^t = p^(a+t)
    refine ⟨a + t, ?_⟩
    rw [hMul, ha, ht, hpq, ← pow_add]
  · -- p ≠ q: F is perfect, E/F separable, finInsepDegree F E = 1
    haveI : PerfectField F := F_perfectField_of_hyp_neq hpq h
    haveI : Algebra.IsSeparable F E := inferInstance
    have hFie : Field.finInsepDegree F E = 1 := Algebra.IsSeparable.finInsepDegree_eq F E
    refine ⟨a, ?_⟩
    rw [hMul, ha, hFie, mul_one]
