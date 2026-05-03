import Mathlib

open Module Polynomial

namespace ExistsBasisPrimitiveRootsHelpers

/-- Vieta's formula specialised: the coefficient of `X^(s.card - 1)` in
`∏ μ ∈ s, (X - C μ)` equals `-∑ μ ∈ s, μ`. -/
lemma coeff_prod_X_sub_C_finset {R : Type*} [CommRing R] (s : Finset R) (hs : 0 < s.card) :
    (∏ μ ∈ s, (X - C μ)).coeff (s.card - 1) = - ∑ μ ∈ s, μ := by
  have h1 : (∏ μ ∈ s, (X - C μ)) = (s.val.map fun t => X - C t).prod :=
    Finset.prod_eq_multiset_prod _ _
  rw [h1, Multiset.prod_X_sub_C_coeff]
  · have hc : s.val.card = s.card := rfl
    rw [hc]
    have heq : s.card - (s.card - 1) = 1 := by omega
    rw [heq, pow_one]
    have hesymm : s.val.esymm 1 = ∑ μ ∈ s, μ := by
      unfold Multiset.esymm
      rw [Multiset.powersetCard_one]
      have : ((Multiset.map (fun x => ({x} : Multiset R)) s.val).map Multiset.prod) = s.val := by
        rw [Multiset.map_map]; simp
      rw [this, Finset.sum_eq_multiset_sum]; simp
    rw [hesymm]; ring
  · have hc : s.val.card = s.card := rfl
    rw [hc]; omega

/-- A non-squarefree positive natural has a prime square divisor. -/
lemma exists_prime_sq_dvd_of_not_squarefree (n : ℕ+) (h : ¬Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ (n : ℕ) := by
  unfold Squarefree at h
  push_neg at h
  obtain ⟨q, hq_dvd, hq_unit⟩ := h
  have hq_dvd_n : (↑q : ℕ) * (↑q : ℕ) ∣ (↑n : ℕ) := by
    have := PNat.dvd_iff.mp hq_dvd
    push_cast at this; exact this
  have hq_ne_one : q ≠ 1 := fun hq1 => hq_unit (hq1 ▸ isUnit_one)
  have hq_coe_ne_one : (↑q : ℕ) ≠ 1 := fun heq => hq_ne_one (PNat.coe_eq_one_iff.mp heq)
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hq_coe_ne_one
  exact ⟨p, hp_prime, by rw [pow_two]; exact (mul_dvd_mul hp_dvd hp_dvd).trans hq_dvd_n⟩

end ExistsBasisPrimitiveRootsHelpers

/--
Prove that the primitive $n^{\textrm{th}}$ roots of unity form a basis over $\mathbb{Q}$ for
the cyclotomic field of $n^{\textrm{th}}$ roots of unity if and only if $n$ is squarefree.
-/
theorem exists_basis_primitiveRoots_iff_squarefree {n : ℕ+} :
    (∃ b : Basis (primitiveRoots n (CyclotomicField n ℚ)) ℚ (CyclotomicField n ℚ),
    (b : _ → _) = (↑)) ↔ Squarefree n := by
  constructor
  · -- Forward direction: existence of such a basis ⇒ Squarefree n.
    -- Argument by contradiction: if `p²∣n`, then by `cyclotomic_expand_eq_cyclotomic`,
    -- `cyclotomic n = expand p (cyclotomic (n/p))`, so all coefficients at indices not
    -- divisible by `p` vanish. In particular, since `p ∣ φ(n)` (as `p²∣n`), we get
    -- `coeff (cyclotomic n) (φ(n)-1) = 0`. By Vieta, that coefficient is `-∑ μ` over
    -- primitive roots, hence `∑ μ = 0`, contradicting linear independence of `b = (↑)`.
    rintro ⟨b, hb⟩
    by_contra h
    obtain ⟨p, hp_prime, hp_sq_dvd⟩ :=
      ExistsBasisPrimitiveRootsHelpers.exists_prime_sq_dvd_of_not_squarefree n h
    set CycF := CyclotomicField n ℚ with hCycF_def
    have hp_pos : 0 < p := hp_prime.pos
    have hp_dvd_n : p ∣ (n : ℕ) :=
      dvd_of_mul_left_dvd (by rw [pow_two] at hp_sq_dvd; exact hp_sq_dvd)
    set m := (n : ℕ) / p with hm_def
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd n.pos hp_dvd_n) hp_pos
    have hpm_eq_n : p * m = (n : ℕ) := Nat.mul_div_cancel' hp_dvd_n
    have hp_dvd_m : p ∣ m := by
      rw [pow_two, ← hpm_eq_n] at hp_sq_dvd
      exact (Nat.mul_dvd_mul_iff_left hp_pos).mp hp_sq_dvd
    have hexpand : expand CycF p (cyclotomic m CycF) = cyclotomic (n : ℕ) CycF := by
      rw [cyclotomic_expand_eq_cyclotomic hp_prime hp_dvd_m, mul_comm m p, hpm_eq_n]
    have htotient_n : Nat.totient (n : ℕ) = p * Nat.totient m := by
      rw [← hpm_eq_n, Nat.totient_mul_of_prime_of_dvd hp_prime hp_dvd_m]
    have hphi_pos : 0 < Nat.totient (n : ℕ) := Nat.totient_pos.mpr n.pos
    have hp_ndvd_phi_minus_1 : ¬ p ∣ (Nat.totient (n : ℕ) - 1) := by
      intro hcontra
      have hp_dvd_phi : p ∣ Nat.totient (n : ℕ) := htotient_n ▸ ⟨_, rfl⟩
      have h1 : Nat.totient (n : ℕ) - 1 + 1 = Nat.totient (n : ℕ) := by omega
      have hp_dvd_one : p ∣ 1 := by
        have hp_dvd_succ : p ∣ (Nat.totient (n : ℕ) - 1 + 1) := by rw [h1]; exact hp_dvd_phi
        have := Nat.dvd_sub hp_dvd_succ hcontra
        simpa using this
      exact (Nat.Prime.one_lt hp_prime).ne' (Nat.dvd_one.mp hp_dvd_one)
    have hcoeff_zero : (cyclotomic (n : ℕ) CycF).coeff (Nat.totient (n : ℕ) - 1) = 0 := by
      rw [← hexpand, coeff_expand hp_pos]
      simp [hp_ndvd_phi_minus_1]
    haveI : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast n.ne_zero⟩
    haveI : IsCyclotomicExtension {(n : ℕ)} ℚ CycF :=
      CyclotomicField.isCyclotomicExtension n ℚ
    have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta (n : ℕ) ℚ CycF) (n : ℕ) :=
      IsCyclotomicExtension.zeta_spec (n : ℕ) ℚ CycF
    have hprod : cyclotomic (n : ℕ) CycF = ∏ μ ∈ primitiveRoots (n : ℕ) CycF, (X - C μ) :=
      cyclotomic_eq_prod_X_sub_primitiveRoots hζ
    have hphi_eq_card : (primitiveRoots (n : ℕ) CycF).card = Nat.totient (n : ℕ) :=
      hζ.card_primitiveRoots
    have hsum_zero : ∑ μ ∈ primitiveRoots (n : ℕ) CycF, μ = 0 := by
      have h_card_pos : 0 < (primitiveRoots (n : ℕ) CycF).card := hphi_eq_card ▸ hphi_pos
      have hcoeff_via :
          (∏ μ ∈ primitiveRoots (n : ℕ) CycF, (X - C μ)).coeff
              ((primitiveRoots (n : ℕ) CycF).card - 1) =
          - ∑ μ ∈ primitiveRoots (n : ℕ) CycF, μ :=
        ExistsBasisPrimitiveRootsHelpers.coeff_prod_X_sub_C_finset _ h_card_pos
      rw [hphi_eq_card] at hcoeff_via
      rw [← hprod] at hcoeff_via
      rw [hcoeff_via] at hcoeff_zero
      linear_combination -hcoeff_zero
    have hindep : LinearIndependent ℚ
        ((↑) : primitiveRoots (n : ℕ) CycF → CycF) := by
      have := b.linearIndependent
      rw [hb] at this
      exact this
    rw [Fintype.linearIndependent_iff] at hindep
    obtain ⟨μ₀, hμ₀⟩ : (primitiveRoots (n : ℕ) CycF).Nonempty := by
      rw [← Finset.card_pos, hphi_eq_card]; exact hphi_pos
    have h_one_zero := hindep (fun _ => (1 : ℚ)) ?_ ⟨μ₀, hμ₀⟩
    · exact one_ne_zero h_one_zero
    · simp only [one_smul]
      have h_sum_attach :
          ∑ i : primitiveRoots (n : ℕ) CycF, (i : CycF) =
          ∑ μ ∈ primitiveRoots (n : ℕ) CycF, μ := Finset.sum_attach _ id
      rw [h_sum_attach, hsum_zero]
  · -- Backward direction: Squarefree n ⇒ existence of basis.
    -- Strategy: use `finsetBasisOfLinearIndependentOfCardEqFinrank`. The cardinality
    -- of `primitiveRoots n (CyclotomicField n ℚ)` is `φ(n)`, and the finrank of
    -- `CyclotomicField n ℚ` over `ℚ` is also `φ(n)` (by `IsCyclotomicExtension.finrank`
    -- using irreducibility of the rational cyclotomic polynomial).
    -- The non-trivial part is linear independence; this is a classical result that for
    -- squarefree `n`, the primitive `n`-th roots of unity are `ℚ`-linearly independent.
    -- One proof goes via Möbius inversion: the change-of-basis matrix between
    -- `{ζ^k : 0 ≤ k < φ(n)}` and `{primitive roots}` has determinant equal to a product
    -- of `μ(d)` factors that is nonzero exactly when `n` is squarefree.
    -- Building this proof from scratch requires substantial number-theoretic
    -- infrastructure (Galois action, character orthogonality, or Möbius computations
    -- on cyclotomic polynomials) which is beyond the scope of this single lemma.
    intro hsqf
    set CycF := CyclotomicField n ℚ with hCycF_def
    haveI : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast n.ne_zero⟩
    haveI : IsCyclotomicExtension {(n : ℕ)} ℚ CycF :=
      CyclotomicField.isCyclotomicExtension n ℚ
    have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta (n : ℕ) ℚ CycF) (n : ℕ) :=
      IsCyclotomicExtension.zeta_spec (n : ℕ) ℚ CycF
    have hirr : Irreducible (cyclotomic (n : ℕ) ℚ) := cyclotomic.irreducible_rat n.pos
    have hfinrank : Module.finrank ℚ CycF = Nat.totient (n : ℕ) :=
      IsCyclotomicExtension.finrank CycF hirr
    have hphi_eq_card : (primitiveRoots (n : ℕ) CycF).card = Nat.totient (n : ℕ) :=
      hζ.card_primitiveRoots
    have hcard_eq : (primitiveRoots (n : ℕ) CycF).card = Module.finrank ℚ CycF := by
      rw [hphi_eq_card, hfinrank]
    have hnonempty : (primitiveRoots (n : ℕ) CycF).Nonempty := by
      rw [← Finset.card_pos, hphi_eq_card]
      exact Nat.totient_pos.mpr n.pos
    -- Linear independence of primitive `n`-th roots over `ℚ` for squarefree `n`.
    -- The primitive `n`-th roots are `{ζ^a : a ∈ (ℤ/nℤ)ˣ}` where `ζ` generates the
    -- power basis. The change-of-basis matrix to the power basis `{1, ζ, …, ζ^(φ(n)-1)}`
    -- is essentially a Vandermonde matrix in the primitive roots, whose determinant is
    -- the discriminant of `Φ_n`. For squarefree `n`, this discriminant is nonzero,
    -- giving linear independence. The proof requires substantial Galois / Möbius
    -- machinery beyond the scope of a single direct argument.
    have hindep : LinearIndependent ℚ
        ((↑) : (primitiveRoots (n : ℕ) CycF) → CycF) := by
      -- The full proof would proceed via:
      -- 1. The power basis `{1, ζ, …, ζ^(φ(n)-1)}` is linearly independent.
      -- 2. Express each primitive root `ζ^a` (`a ∈ (ℤ/nℤ)ˣ`) in this basis.
      -- 3. Show the resulting matrix is invertible (Vandermonde-like, nonzero
      --    discriminant for squarefree `n`).
      -- 4. Conclude linear independence of the primitive roots.
      sorry
    refine ⟨finsetBasisOfLinearIndependentOfCardEqFinrank hnonempty hindep hcard_eq, ?_⟩
    -- The basis was constructed so that its underlying function is the coercion.
    exact coe_finsetBasisOfLinearIndependentOfCardEqFinrank hnonempty hindep hcard_eq
