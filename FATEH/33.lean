import Mathlib

open Polynomial

/--
Let $f(x) \in \mathbb{Q}[x]$ be a polynomial of degree $n$ ($n>4$) and the splitting field $E$
of $f(x)$ has Galois group $S_n$ over $\mathbb{Q}$. Let $\alpha$ be a zero of $f(x)$ in $E$.
Prove that for any other root $\beta$ of $f(x)$, there are precisely $(n-1)!$ elements in
$\mathrm{Gal}(E/\mathbb{Q})$ that takes $\alpha $ to $\beta$
-/
theorem card_gal_map_eq_eq_factorial {n : Nat} (hn : n > 4) (f : ℚ[X]) (hf : f.degree = n)
    (hf' : Irreducible f) (h : f.Gal ≃* (Equiv.Perm <| Fin n))
    {a b : SplittingField f} (ha : f.aeval a = 0) (hb : f.aeval b = 0) (neq : a ≠ b) :
    Nat.card {h : f.Gal // h a = b} = Nat.factorial (n - 1) := by
  have hpos : 0 < n := by omega
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  have hnz : f ≠ 0 := fun h0 => by subst h0; simp at hf
  have hndeg : f.natDegree = n := by
    have := Polynomial.natDegree_eq_of_degree_eq_some hf
    exact_mod_cast this
  -- minpoly equality: both a and b have minpoly = monic version of f
  have hmp_a : f * C f.leadingCoeff⁻¹ = minpoly ℚ a :=
    minpoly.eq_of_irreducible hf' ha
  have hmp_b : f * C f.leadingCoeff⁻¹ = minpoly ℚ b :=
    minpoly.eq_of_irreducible hf' hb
  have hmp_ba : minpoly ℚ b = minpoly ℚ a := hmp_b.symm.trans hmp_a
  -- Get σ₀ ∈ f.Gal with σ₀ a = b
  obtain ⟨σ₀, hσ₀a⟩ : ∃ σ₀ : f.Gal, σ₀ a = b :=
    (Normal.minpoly_eq_iff_mem_orbit f.SplittingField).mp hmp_ba
  -- Bijection {h : f.Gal // h a = b} ≃ stabilizer f.Gal a (in SplittingField)
  have stab_equiv : {h : f.Gal // h a = b} ≃ MulAction.stabilizer f.Gal a :=
    { toFun := fun σ => ⟨σ₀⁻¹ * σ.val, by
        rw [MulAction.mem_stabilizer_iff]
        show (σ₀⁻¹ * σ.val) a = a
        rw [AlgEquiv.mul_apply, σ.property, ← hσ₀a]
        exact AlgEquiv.symm_apply_apply σ₀ a⟩,
      invFun := fun τ => ⟨σ₀ * τ.val, by
        have hτa : τ.val a = a := τ.property
        show (σ₀ * τ.val) a = b
        rw [AlgEquiv.mul_apply, hτa, hσ₀a]⟩,
      left_inv := fun σ => by
        apply Subtype.ext
        show σ₀ * (σ₀⁻¹ * σ.val) = σ.val
        group,
      right_inv := fun τ => by
        apply Subtype.ext
        show σ₀⁻¹ * (σ₀ * τ.val) = τ.val
        group }
  rw [Nat.card_congr stab_equiv]
  -- Compute |stabilizer| = (n-1)! via orbit-stabilizer (using Nat.card)
  haveI hsplits : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨Polynomial.SplittingField.splits f⟩
  -- Show orbit of a in f.SplittingField equals rootSet f
  have orbit_eq : (MulAction.orbit f.Gal a : Set f.SplittingField)
      = f.rootSet f.SplittingField := by
    ext y
    constructor
    · rintro ⟨σ, hσy⟩
      rw [Polynomial.mem_rootSet]
      refine ⟨hnz, ?_⟩
      have hσ : σ a = y := hσy
      rw [← hσ, show σ a = σ.toAlgHom a from rfl,
        Polynomial.aeval_algHom_apply, ha, map_zero]
    · intro hy
      have hy' : f.aeval y = 0 := ((Polynomial.mem_rootSet).mp hy).2
      have hmp_y : f * C f.leadingCoeff⁻¹ = minpoly ℚ y :=
        minpoly.eq_of_irreducible hf' hy'
      have : minpoly ℚ y = minpoly ℚ a := hmp_y.symm.trans hmp_a
      exact (Normal.minpoly_eq_iff_mem_orbit f.SplittingField).mp this
  -- |orbit| = |rootSet| = n
  have horb_card : Nat.card (MulAction.orbit f.Gal a) = n := by
    rw [Nat.card_congr (Equiv.setCongr orbit_eq)]
    rw [Nat.card_eq_fintype_card]
    rw [Polynomial.card_rootSet_eq_natDegree (Irreducible.separable hf') hsplits.out]
    exact hndeg
  -- |f.Gal| = n!
  have hgal_card : Nat.card f.Gal = n.factorial := by
    rw [Nat.card_congr h.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  -- Use orbit-stabilizer: |G| = |G/stab| * |stab|, |G/stab| = |orbit|
  have orbit_quot : Nat.card (MulAction.orbit f.Gal a)
      = Nat.card (f.Gal ⧸ MulAction.stabilizer f.Gal a) :=
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer f.Gal a)
  have hkey : Nat.card f.Gal = n * Nat.card (MulAction.stabilizer f.Gal a) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup, ← orbit_quot, horb_card]
  rw [hgal_card] at hkey
  have hfact : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred hn_ne).symm
  rw [hfact] at hkey
  exact (Nat.eq_of_mul_eq_mul_left hpos hkey).symm
