import Mathlib

open MvPolynomial Ideal
/--
Let \( R \) be an integral domain and let \( i, j \) be relatively prime integers. Prove that the ideal \( (x^i - y^j) \) is a prime ideal in \( R[x, y] \).
-/
theorem span_pow_sub_pow_isPrime_of_coprime {R : Type} [CommRing R] [IsDomain R] {i j : ℕ}
    (hi : i > 0) (hj : j > 0) (h : Nat.Coprime i j) :
    (span {(X 0 ^ i - X 1 ^ j : MvPolynomial (Fin 2) R)}).IsPrime := by
  classical
  -- Define φ : MvPolynomial (Fin 2) R →+* R[t]: X 0 ↦ t^j, X 1 ↦ t^i.
  let f : Fin 2 → Polynomial R := fun k => Polynomial.X ^ (if k = 0 then j else i)
  let φ : MvPolynomial (Fin 2) R →+* Polynomial R := MvPolynomial.eval₂Hom Polynomial.C f
  have hf0 : f 0 = Polynomial.X ^ j := by simp [f]
  have hf1 : f 1 = Polynomial.X ^ i := by simp [f]
  have hφ_X0 : φ (X 0) = Polynomial.X ^ j := by
    show MvPolynomial.eval₂Hom Polynomial.C f (X 0) = _
    rw [MvPolynomial.eval₂Hom_X', hf0]
  have hφ_X1 : φ (X 1) = Polynomial.X ^ i := by
    show MvPolynomial.eval₂Hom Polynomial.C f (X 1) = _
    rw [MvPolynomial.eval₂Hom_X', hf1]
  -- φ kills the generator x_0^i - x_1^j.
  have hφ_gen : φ ((X 0)^i - (X 1)^j : MvPolynomial (Fin 2) R) = 0 := by
    rw [map_sub, map_pow, map_pow, hφ_X0, hφ_X1, ← pow_mul, ← pow_mul, mul_comm i j, sub_self]
  -- Reduce: prove ker φ = span {x_0^i - x_1^j}.
  suffices h_eq : RingHom.ker φ = span ({(X 0)^i - (X 1)^j} : Set (MvPolynomial (Fin 2) R)) by
    rw [← h_eq]
    exact RingHom.ker_isPrime φ
  refine le_antisymm ?_ ?_
  · -- HARD direction: ker φ ⊆ span.
    -- Strategy: use finSuccEquiv to view R[x_0, x_1] as A[Y] with A = MvPolynomial (Fin 1) R.
    -- The polynomial x_0^i - x_1^j becomes monic g = Y^i - C(x^j) of degree i in Y.
    -- Use modByMonic to decompose: E p = g * q + r with deg r < i.
    -- Show ψ(r) = 0, where ψ extends ψ_A : A → R[t], x ↦ t^i, by Y ↦ t^j.
    -- The key residue lemma: ψ restricted to "deg < i" is injective, hence r = 0.
    -- Hence g | E p, hence (x_0^i - x_1^j) | p.
    intro p hp
    have hp0 : φ p = 0 := hp
    let E : MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 1) R) :=
      MvPolynomial.finSuccEquiv R 1
    let ψ_A : MvPolynomial (Fin 1) R →+* Polynomial R :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 => Polynomial.X ^ i)
    let ψ : Polynomial (MvPolynomial (Fin 1) R) →+* Polynomial R :=
      Polynomial.eval₂RingHom ψ_A (Polynomial.X ^ j)
    let g : Polynomial (MvPolynomial (Fin 1) R) :=
      (Polynomial.X : Polynomial (MvPolynomial (Fin 1) R)) ^ i -
        Polynomial.C ((MvPolynomial.X (0 : Fin 1)) ^ j)
    have hg_monic : g.Monic := Polynomial.monic_X_pow_sub_C _ hi.ne'
    have hg_natDeg : g.natDegree = i := Polynomial.natDegree_X_pow_sub_C
    -- E maps the generator to g.
    have hE_X0 : E (X (0 : Fin 2)) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hE_X1 : E (X (1 : Fin 2)) = Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
      show MvPolynomial.finSuccEquiv R 1 (X 1) = _
      have : (1 : Fin 2) = Fin.succ 0 := rfl
      rw [this]
      exact MvPolynomial.finSuccEquiv_X_succ
    have hE_gen : E ((X 0)^i - (X 1)^j : MvPolynomial (Fin 2) R) = g := by
      show MvPolynomial.finSuccEquiv R 1 ((X 0)^i - (X 1)^j) = g
      rw [map_sub, map_pow, map_pow, hE_X0, hE_X1]
      show Polynomial.X ^ i - Polynomial.C (MvPolynomial.X (0 : Fin 1)) ^ j =
        Polynomial.X ^ i - Polynomial.C ((MvPolynomial.X (0 : Fin 1)) ^ j)
      rw [← Polynomial.C_pow]
    -- φ = ψ ∘ E.
    have hφ_eq : ∀ x : MvPolynomial (Fin 2) R, φ x = ψ (E x) := by
      have h_alg_hom : (φ : MvPolynomial (Fin 2) R →+* Polynomial R) =
          ψ.comp (E : MvPolynomial (Fin 2) R →+* Polynomial (MvPolynomial (Fin 1) R)) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          show MvPolynomial.eval₂Hom Polynomial.C f (MvPolynomial.C r) =
            ψ (E (MvPolynomial.C r))
          rw [MvPolynomial.eval₂Hom_C]
          have hEC : E (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
            show MvPolynomial.finSuccEquiv R 1 (MvPolynomial.C r) = _
            rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]; rfl
          rw [hEC]
          show Polynomial.C r = Polynomial.eval₂ ψ_A (Polynomial.X ^ j)
            (Polynomial.C (MvPolynomial.C r))
          rw [Polynomial.eval₂_C]
          show Polynomial.C r = MvPolynomial.eval₂Hom Polynomial.C _ (MvPolynomial.C r)
          rw [MvPolynomial.eval₂Hom_C]
        · intro k
          fin_cases k
          · show φ (X 0) = ψ (E (X 0))
            rw [hφ_X0, hE_X0]
            show Polynomial.X ^ j = Polynomial.eval₂ ψ_A (Polynomial.X ^ j) Polynomial.X
            rw [Polynomial.eval₂_X]
          · show φ (X 1) = ψ (E (X 1))
            rw [hφ_X1, hE_X1]
            show Polynomial.X ^ i = Polynomial.eval₂ ψ_A (Polynomial.X ^ j)
              (Polynomial.C (MvPolynomial.X (0 : Fin 1)))
            rw [Polynomial.eval₂_C]
            show Polynomial.X ^ i = MvPolynomial.eval₂Hom Polynomial.C _ (MvPolynomial.X 0)
            rw [MvPolynomial.eval₂Hom_X']
      intro x
      have := congr_fun (congr_arg (fun (h : _ →+* _) => (h : _ → _)) h_alg_hom) x
      exact this
    -- ψ kills g.
    have hψ_g : ψ g = 0 := by
      show Polynomial.eval₂ ψ_A (Polynomial.X ^ j) g = 0
      show Polynomial.eval₂ ψ_A (Polynomial.X ^ j)
        (Polynomial.X ^ i - Polynomial.C ((MvPolynomial.X (0 : Fin 1)) ^ j)) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hψA_X : ψ_A (MvPolynomial.X (0 : Fin 1)) = Polynomial.X ^ i := by
        show MvPolynomial.eval₂Hom Polynomial.C _ (MvPolynomial.X 0) = _
        rw [MvPolynomial.eval₂Hom_X']
      rw [map_pow, hψA_X, ← pow_mul, ← pow_mul, mul_comm i j, sub_self]
    -- modByMonic decomposition: E p = g * q + r with deg r < i.
    let r : Polynomial (MvPolynomial (Fin 1) R) := E p %ₘ g
    let q : Polynomial (MvPolynomial (Fin 1) R) := E p /ₘ g
    have hEp_decomp : E p = r + g * q := by
      have := Polynomial.modByMonic_add_div (E p) hg_monic
      linear_combination -this
    -- ψ(E p) = 0 since φ(p) = 0.
    have hψ_Ep : ψ (E p) = 0 := by rw [← hφ_eq]; exact hp0
    -- Therefore ψ(r) = 0.
    have hψ_r : ψ r = 0 := by
      have h1 : ψ (E p) = ψ r + ψ (g * q) := by rw [hEp_decomp, map_add]
      rw [hψ_Ep, map_mul, hψ_g, zero_mul, add_zero] at h1
      exact h1.symm
    -- r has natDegree < i.
    have hr_natDeg : r.natDegree < i := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]; exact hi
      · have h1 : r.degree < g.degree := Polynomial.degree_modByMonic_lt (E p) hg_monic
        rw [Polynomial.degree_eq_natDegree hr0,
            Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_natDeg] at h1
        exact_mod_cast h1
    -- KEY LEMMA: ψ(r) = 0 and natDegree r < i implies r = 0.
    -- This uses the residue argument: gcd(i, j) = 1 implies different t-residues.
    have hr_zero : r = 0 := by
      sorry
    -- Hence E p = g * q.
    have hEp_eq : E p = g * q := by rw [hEp_decomp, hr_zero, zero_add]
    have hg_div : g ∣ E p := ⟨q, hEp_eq⟩
    -- Pull back: (X 0^i - X 1^j) ∣ p.
    rw [Ideal.mem_span_singleton]
    obtain ⟨q', hq'⟩ := hg_div
    refine ⟨E.symm q', ?_⟩
    apply E.injective
    rw [map_mul, hE_gen, AlgEquiv.apply_symm_apply]
    exact hq'
  · -- Easy direction: span ⊆ ker.
    rw [span_le, Set.singleton_subset_iff]
    show ((X 0)^i - (X 1)^j : MvPolynomial (Fin 2) R) ∈ RingHom.ker φ
    rw [RingHom.mem_ker]
    exact hφ_gen
