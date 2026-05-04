import Mathlib

open IntermediateField Polynomial

/-!
# Lüroth-style degree computation

Goal: For coprime non-constant `f, g ∈ F[X]`, with `α := f/g ∈ RatFunc F`,
prove `[RatFunc F : F⟮α⟯] = max (deg f) (deg g)`.

Strategy (high level):
1. `RatFunc.X` is a root of `P(Y) := f(Y) - C(α) * g(Y) ∈ F⟮α⟯[Y]`, so `RatFunc.X` is integral over `F⟮α⟯`.
2. `F⟮α⟯⟮RatFunc.X⟯ = ⊤` because `RatFunc F = F(X)`.
3. `P` is irreducible (via Gauss's lemma + coprimality of `f, g`), and `P.natDegree = max f.natDegree g.natDegree`.
4. Therefore `minpoly F⟮α⟯ RatFunc.X` has the same degree as `P`, and the result follows from
   `IntermediateField.adjoin.finrank` together with `F⟮α⟯⟮RatFunc.X⟯ = ⊤`.

The hard subproblem is step 3 (irreducibility); see `aux_irreducible_P` below.
-/

section LurothAux

variable {F : Type} [Field F]

/-- The candidate minimal polynomial `P(Y) = f.map ι (Y) - C(α) · g.map ι (Y)` of
`RatFunc.X` over `F⟮α⟯`, where `α = f/g`. -/
private noncomputable def lurothP (K : IntermediateField F (RatFunc F)) (f g : F[X])
    (α : K) : K[X] :=
  f.map (algebraMap F K) - Polynomial.C α * g.map (algebraMap F K)

/-- `RatFunc.X` is a root of the polynomial `f(Y) - (f/g) · g(Y) = 0` over `F⟮f/g⟯`. -/
private lemma aeval_lurothP_X (f g : F[X]) (hg : g ≠ 0) :
    (lurothP F⟮(f : RatFunc F) / g⟯ f g
      ⟨(f : RatFunc F) / g, IntermediateField.mem_adjoin_simple_self _ _⟩).aeval
        (RatFunc.X : RatFunc F) = 0 := by
  classical
  unfold lurothP
  have hg' : (g : RatFunc F) ≠ 0 := fun h => hg <| by
    have : (algebraMap F[X] (RatFunc F)) g = 0 := h
    exact (IsFractionRing.to_map_eq_zero_iff (R := F[X]) (K := RatFunc F)).1 this
  rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap]
  rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap]
  have hα : (algebraMap (F⟮(f : RatFunc F) / g⟯) (RatFunc F))
              ⟨(f : RatFunc F) / g, IntermediateField.mem_adjoin_simple_self _ _⟩
              = (f : RatFunc F) / g := rfl
  rw [hα]
  show (f : RatFunc F) - (f : RatFunc F) / (g : RatFunc F) * (g : RatFunc F) = 0
  field_simp
  ring

/-- Step 2: any intermediate field `K ⊇ F` adjoined with `RatFunc.X` is the whole `RatFunc F`,
because `F⟮RatFunc.X⟯ = ⊤` already. -/
private lemma adjoin_ratFunc_X_eq_top
    (K : IntermediateField F (RatFunc F)) :
    K⟮(RatFunc.X : RatFunc F)⟯ = ⊤ := by
  classical
  -- It suffices to show the smaller intermediate field `F⟮X⟯` is `⊤`.
  apply IntermediateField.adjoin_eq_top_of_adjoin_eq_top (F := F)
  -- Now show `F⟮{RatFunc.X}⟯ = ⊤`.
  refine top_unique fun r _ => ?_
  -- Every `r : RatFunc F` is a quotient of two polynomials evaluated at `RatFunc.X`,
  -- and the intermediate field is closed under such operations.
  have hX : (RatFunc.X : RatFunc F) ∈
      IntermediateField.adjoin F ({RatFunc.X} : Set (RatFunc F)) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  -- Show: for every polynomial `p`, `algebraMap F[X] (RatFunc F) p ∈ F⟮X⟯`.
  have hpoly : ∀ p : F[X], (algebraMap F[X] (RatFunc F)) p ∈
      IntermediateField.adjoin F ({RatFunc.X} : Set (RatFunc F)) := by
    intro p
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    -- `aeval RatFunc.X p` is a polynomial expression in `RatFunc.X` and constants from `F`.
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa [map_add] using add_mem hp hq
    | monomial n a =>
      simp only [Polynomial.aeval_monomial]
      refine mul_mem ?_ (pow_mem hX n)
      -- `(algebraMap F (RatFunc F)) a ∈ F⟮X⟯`.
      exact (IntermediateField.algebraMap_mem _ a)
  -- Now `r = num r / denom r`, both are polynomial-in-X images, so `r ∈ F⟮X⟯`.
  have := RatFunc.num_div_denom r
  rw [← this]
  exact div_mem (hpoly _) (hpoly _)

/- Step 3 + integrality (the deep content, isolated):

When `f, g ∈ F[X]` are non-zero, coprime, and not both constant, the element `RatFunc.X`
is integral over `F⟮f/g⟯`, and the natDegree of its minimal polynomial is
`max f.natDegree g.natDegree`.

The full proof bundles together:
* `lurothP` has natDegree `max f.natDegree g.natDegree` (a leading-coefficient case
  analysis using transcendence of `f/g` over `F`);
* `lurothP` is irreducible in `F⟮f/g⟯[Y]` (Gauss's lemma transfer between `F[Y][α]` and
  `F(α)[Y]`, using `IsPrimitive.irreducible_iff_irreducible_map_fraction_map`);
* therefore `lurothP` and `minpoly F⟮f/g⟯ RatFunc.X` are associated, so they share natDegree.

All steps are fully formalized below. The deep content
(`le_natDegree_minpoly_ratFunc_X`: irreducibility of `lurothP` via Gauss's lemma) is
proved via a swap-iso `F[X][Y] ≃ₐ[F] F[Y][X]`, primitivity of the lifted polynomial
in `F[X][Y]`, and transport through the algebra equivalence `RatFunc F ≃ₐ[F] F⟮f/g⟯`. -/
/-- Helper: the natDegree of `lurothP` equals `max f.natDegree g.natDegree`.
This is a leading-coefficient case analysis; in the equal-degree case it
uses the fact that `f/g ∉ F` (combined with coprimality). -/
private lemma lurothP_natDegree
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    (lurothP F⟮(f : RatFunc F) / g⟯ f g
      ⟨(f : RatFunc F) / g, IntermediateField.mem_adjoin_simple_self _ _⟩).natDegree =
      max f.natDegree g.natDegree := by
  classical
  set K := F⟮(f : RatFunc F) / g⟯
  set α : K := ⟨(f : RatFunc F) / g, IntermediateField.mem_adjoin_simple_self _ _⟩
  unfold lurothP
  set fK := f.map (algebraMap F K)
  set gK := g.map (algebraMap F K)
  have hα_eq : (algebraMap K (RatFunc F)) α = (f : RatFunc F) / g := rfl
  have hg' : (g : RatFunc F) ≠ 0 := by
    intro h0
    apply hg
    exact (IsFractionRing.to_map_eq_zero_iff (R := F[X]) (K := RatFunc F)).1 h0
  have hα_ne : α ≠ 0 := by
    intro h
    have hαR : (algebraMap K (RatFunc F)) α = 0 := by rw [h, map_zero]
    rw [hα_eq] at hαR
    rw [div_eq_zero_iff] at hαR
    rcases hαR with h1 | h1
    · apply hf
      exact (IsFractionRing.to_map_eq_zero_iff (R := F[X]) (K := RatFunc F)).1 h1
    · exact hg' h1
  have hfK_deg : fK.natDegree = f.natDegree := Polynomial.natDegree_map _
  have hgK_deg : gK.natDegree = g.natDegree := Polynomial.natDegree_map _
  have hCgK_deg : (Polynomial.C α * gK).natDegree = g.natDegree := by
    rw [Polynomial.natDegree_C_mul hα_ne, hgK_deg]
  rcases lt_trichotomy f.natDegree g.natDegree with hlt | heq | hgt
  · -- f.natDegree < g.natDegree
    rw [sub_eq_add_neg]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · rw [Polynomial.natDegree_neg, hCgK_deg]
      exact (max_eq_right_of_lt hlt).symm
    · rw [Polynomial.natDegree_neg, hCgK_deg, hfK_deg]
      exact hlt
  · -- equal-degree case: leading coefficients don't cancel because f/g ∉ F.
    have h_le : (fK - Polynomial.C α * gK).natDegree ≤ f.natDegree := by
      have := Polynomial.natDegree_sub_le fK (Polynomial.C α * gK)
      rw [hfK_deg, hCgK_deg, ← heq, max_self] at this
      exact this
    have hcoeff_fK : fK.coeff f.natDegree = algebraMap F K f.leadingCoeff := by
      show (Polynomial.map (algebraMap F K) f).coeff f.natDegree = _
      rw [Polynomial.coeff_map]
      rfl
    have hcoeff_CgK : (Polynomial.C α * gK).coeff f.natDegree =
        α * algebraMap F K g.leadingCoeff := by
      rw [Polynomial.coeff_C_mul]
      show α * (Polynomial.map (algebraMap F K) g).coeff f.natDegree = _
      rw [Polynomial.coeff_map]
      rw [heq]
      rfl
    have hcoeff : (fK - Polynomial.C α * gK).coeff f.natDegree =
        algebraMap F K f.leadingCoeff - α * algebraMap F K g.leadingCoeff := by
      rw [Polynomial.coeff_sub, hcoeff_fK, hcoeff_CgK]
    have hcoeff_ne : (fK - Polynomial.C α * gK).coeff f.natDegree ≠ 0 := by
      rw [hcoeff]
      intro h
      have h1 : α * algebraMap F K g.leadingCoeff = algebraMap F K f.leadingCoeff := by
        have h' := sub_eq_zero.mp h
        linear_combination -h'
      have hglc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
      have hglc_K_ne : algebraMap F K g.leadingCoeff ≠ 0 := by
        rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
      have hα_val : α =
          algebraMap F K f.leadingCoeff / algebraMap F K g.leadingCoeff := by
        rw [eq_div_iff hglc_K_ne]
        exact h1
      have hαR_val : (algebraMap K (RatFunc F)) α =
          (algebraMap K (RatFunc F)) (algebraMap F K f.leadingCoeff /
            algebraMap F K g.leadingCoeff) := by
        rw [hα_val]
      rw [map_div₀] at hαR_val
      rw [hα_eq] at hαR_val
      have h_alg : ∀ c : F, (algebraMap K (RatFunc F)) (algebraMap F K c) =
          algebraMap F (RatFunc F) c := fun c => by
        rw [← IsScalarTower.algebraMap_apply F K (RatFunc F)]
      rw [h_alg, h_alg] at hαR_val
      have hglc_R_ne : (algebraMap F (RatFunc F)) g.leadingCoeff ≠ 0 := by
        rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
      rw [div_eq_div_iff hg' hglc_R_ne] at hαR_val
      have h_alg2 : ∀ c : F, (algebraMap F (RatFunc F)) c =
          (algebraMap F[X] (RatFunc F)) (Polynomial.C c) := fun c => by
        show (algebraMap F (RatFunc F)) c = (algebraMap F[X] (RatFunc F)) (Polynomial.C c)
        rw [show Polynomial.C c = (algebraMap F F[X]) c from rfl]
        rw [← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
      rw [h_alg2, h_alg2] at hαR_val
      have hf_eq : (f : RatFunc F) = algebraMap F[X] (RatFunc F) f := rfl
      have hg_eq : (g : RatFunc F) = algebraMap F[X] (RatFunc F) g := rfl
      rw [hf_eq, hg_eq, ← map_mul, ← map_mul] at hαR_val
      have heq_poly : f * Polynomial.C g.leadingCoeff = Polynomial.C f.leadingCoeff * g :=
        IsFractionRing.injective F[X] (RatFunc F) hαR_val
      set c := f.leadingCoeff / g.leadingCoeff with hc_def
      have hglcC_ne : (Polynomial.C g.leadingCoeff : F[X]) ≠ 0 :=
        Polynomial.C_ne_zero.mpr hglc_ne
      have hf_eq_cg : f = Polynomial.C c * g := by
        have step : f * Polynomial.C g.leadingCoeff =
            (Polynomial.C c * g) * Polynomial.C g.leadingCoeff := by
          rw [hc_def]
          rw [mul_assoc, mul_comm g, ← mul_assoc, ← Polynomial.C_mul,
              div_mul_cancel₀ _ hglc_ne]
          exact heq_poly
        exact mul_right_cancel₀ hglcC_ne step
      have hg_dvd_f : g ∣ f := ⟨Polynomial.C c, by rw [hf_eq_cg, mul_comm]⟩
      have hu : IsUnit g := hcoprime.isUnit_of_dvd' hg_dvd_f (dvd_refl g)
      have hgdeg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hfdeg0 : f.natDegree = 0 := by rw [heq, hgdeg0]
      exact hfg ⟨hfdeg0, hgdeg0⟩
    have h_ge : f.natDegree ≤ (fK - Polynomial.C α * gK).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    have hP_deg : (fK - Polynomial.C α * gK).natDegree = f.natDegree :=
      le_antisymm h_le h_ge
    rw [hP_deg, ← heq, max_self]
  · -- f.natDegree > g.natDegree
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [hfK_deg]
      exact (max_eq_left_of_lt hgt).symm
    · rw [hfK_deg, hCgK_deg]
      exact hgt

/-- Helper: the candidate polynomial `lurothP` is non-zero in `F⟮f/g⟯[Y]`.
Follows from `lurothP_natDegree`: if `P = 0`, then `0 = max f.natDegree g.natDegree`,
contradicting `hfg`. -/
private lemma lurothP_ne_zero
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    lurothP F⟮(f : RatFunc F) / g⟯ f g
      ⟨(f : RatFunc F) / g, IntermediateField.mem_adjoin_simple_self _ _⟩ ≠ 0 := by
  classical
  intro hP
  have hdeg := lurothP_natDegree hf hg hcoprime hfg
  rw [hP] at hdeg
  simp only [Polynomial.natDegree_zero] at hdeg
  exact hfg ⟨by omega, by omega⟩

/-! ### Irreducibility of `lurothP`

We construct an irreducible polynomial in `F[X][X]` whose image under appropriate maps is
`lurothP`, and use Gauss's lemma to transfer irreducibility from `F[X][X]` to `(RatFunc F)[X]`,
and then through an algebra equivalence `RatFunc F ≃ₐ[F] F⟮f/g⟯` to `K[X]`. -/

/-- The "swap" algebra map `F[X][X] →ₐ[F] F[X][X]` swapping the inner and outer `X`:
sends the inner `X` (i.e., `C(Polynomial.X)`) to the outer `X` (`Polynomial.X`), and
the outer `X` to the inner `X` (`Polynomial.C Polynomial.X`). Composed with itself, gives
the identity. -/
private noncomputable def swapPP (F : Type) [Field F] : F[X][X] →ₐ[F] F[X][X] :=
  Polynomial.aevalTower
    (Polynomial.aeval (Polynomial.X : F[X][X]))
    (Polynomial.C (Polynomial.X : F[X]) : F[X][X])

@[simp]
private lemma swapPP_C_X (F : Type) [Field F] :
    swapPP F (Polynomial.C (Polynomial.X : F[X])) = (Polynomial.X : F[X][X]) := by
  unfold swapPP
  rw [Polynomial.aevalTower_C]
  simp

@[simp]
private lemma swapPP_X (F : Type) [Field F] :
    swapPP F (Polynomial.X : F[X][X]) = Polynomial.C (Polynomial.X : F[X]) := by
  unfold swapPP
  rw [Polynomial.aevalTower_X]

@[simp]
private lemma swapPP_C_C (F : Type) [Field F] (a : F) :
    swapPP F (Polynomial.C (Polynomial.C a : F[X])) = Polynomial.C (Polynomial.C a : F[X]) := by
  unfold swapPP
  rw [Polynomial.aevalTower_C]
  simp

/-- Composition of `swapPP` with itself is the identity on `F[X][X]`. -/
private lemma swapPP_swapPP (F : Type) [Field F] :
    (swapPP F).comp (swapPP F) = AlgHom.id F (F[X][X]) := by
  apply Polynomial.algHom_ext'
  · -- agree on C : F[X] → F[X][X]
    apply Polynomial.algHom_ext
    -- LHS = (swapPP F) ((swapPP F) (C (X : F[X])))
    show (swapPP F) ((swapPP F) (Polynomial.C (Polynomial.X : F[X]))) =
      Polynomial.C (Polynomial.X : F[X])
    rw [swapPP_C_X]
    exact swapPP_X F
  · -- agree on Polynomial.X (outer)
    show (swapPP F) ((swapPP F) (Polynomial.X : F[X][X])) =
      (Polynomial.X : F[X][X])
    rw [swapPP_X]
    exact swapPP_C_X F

/-- The swap iso `F[X][X] ≃ₐ[F] F[X][X]`. -/
private noncomputable def swapPPequiv (F : Type) [Field F] : F[X][X] ≃ₐ[F] F[X][X] :=
  AlgEquiv.ofAlgHom (swapPP F) (swapPP F) (swapPP_swapPP F) (swapPP_swapPP F)

@[simp]
private lemma swapPPequiv_apply (F : Type) [Field F] (p : F[X][X]) :
    swapPPequiv F p = swapPP F p := rfl

/-- The lifted candidate polynomial `Q ∈ F[X][X]`, viewing `f, g : F[X]` as polynomials
in the *outer* variable. `Q = f.map C - C(X) * g.map C` corresponds to `f(Y) - X·g(Y)`. -/
private noncomputable def lurothQ (f g : F[X]) : F[X][X] :=
  f.map Polynomial.C - Polynomial.C (Polynomial.X : F[X]) * g.map Polynomial.C

/-- The polynomial `Q' ∈ F[X][X]` corresponding to `lurothQ` after the swap, namely
`C(f) - X · C(g)`, viewing `f, g : F[X]` as constants in the outer variable. -/
private noncomputable def lurothQ' (f g : F[X]) : F[X][X] :=
  Polynomial.C f - Polynomial.X * Polynomial.C g

/-- `swapPP (f.map C) = C f` for any `f : F[X]`. -/
private lemma swapPP_map_C (F : Type) [Field F] (f : F[X]) :
    swapPP F (f.map (Polynomial.C : F →+* F[X])) = Polynomial.C f := by
  classical
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, hp, hq, Polynomial.C_add]
  | monomial n a =>
    rw [Polynomial.map_monomial]
    rw [show (Polynomial.monomial n (Polynomial.C a) : F[X][X]) =
      Polynomial.C (Polynomial.C a) * (Polynomial.X : F[X][X])^n from by
        rw [← Polynomial.C_mul_X_pow_eq_monomial]]
    rw [map_mul, swapPP_C_C, map_pow, swapPP_X]
    rw [show (Polynomial.monomial n a : F[X]) =
      Polynomial.C a * Polynomial.X^n from by rw [← Polynomial.C_mul_X_pow_eq_monomial]]
    rw [Polynomial.C_mul, Polynomial.C_pow]

/-- `swapPP` applied to `lurothQ` produces `lurothQ'`. -/
private lemma swapPP_lurothQ (f g : F[X]) :
    swapPP F (lurothQ f g) = lurothQ' f g := by
  classical
  unfold lurothQ lurothQ'
  rw [map_sub, map_mul, swapPP_C_X, swapPP_map_C, swapPP_map_C]

/-- `swapPP` applied to `lurothQ'` produces `lurothQ` (using that `swapPP ∘ swapPP = id`). -/
private lemma swapPP_lurothQ' (f g : F[X]) :
    swapPP F (lurothQ' f g) = lurothQ f g := by
  have h := congrArg (fun φ => φ (lurothQ f g)) (swapPP_swapPP F)
  simp only [AlgHom.id_apply, AlgHom.comp_apply] at h
  rw [swapPP_lurothQ] at h
  exact h

/-- `lurothQ'` is irreducible in `F[X][X]`: it is a degree-1 polynomial in the outer X
with coefficients `C f` and `-C g` in `F[X]`, which are coprime since `f, g` are coprime. -/
private lemma lurothQ'_irreducible
    {f g : F[X]} (hg : g ≠ 0) (hcoprime : IsCoprime f g) :
    Irreducible (lurothQ' f g) := by
  classical
  unfold lurothQ'
  apply Polynomial.irreducible_of_degree_eq_one_of_isRelPrime_coeff
  · -- degree = 1
    have hCg_ne : (Polynomial.C g : F[X][X]) ≠ 0 := Polynomial.C_ne_zero.mpr hg
    -- Compute degree of C f - X * C g.
    have h1 : Polynomial.X * Polynomial.C g = Polynomial.monomial 1 g := by
      rw [Polynomial.X_mul, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring
    have h_deg_X_Cg : (Polynomial.X * Polynomial.C g : F[X][X]).degree = 1 := by
      rw [h1, Polynomial.degree_monomial 1 hg]; rfl
    have h_deg_Cf : (Polynomial.C f : F[X][X]).degree ≤ 0 := Polynomial.degree_C_le
    have h_lt : (Polynomial.C f : F[X][X]).degree < (Polynomial.X * Polynomial.C g : F[X][X]).degree := by
      rw [h_deg_X_Cg]
      exact lt_of_le_of_lt h_deg_Cf (by decide)
    rw [Polynomial.degree_sub_eq_right_of_degree_lt h_lt, h_deg_X_Cg]
  · -- coeffs are coprime: coeff 0 = C f, coeff 1 = -C g
    have hcoeff0 : (Polynomial.C f - Polynomial.X * Polynomial.C g).coeff 0 = f := by
      simp [Polynomial.coeff_sub, Polynomial.coeff_C]
    have hcoeff1 : (Polynomial.C f - Polynomial.X * Polynomial.C g).coeff 1 = -g := by
      simp [Polynomial.coeff_sub, Polynomial.coeff_C]
    rw [hcoeff0, hcoeff1]
    -- IsRelPrime f (-g): IsRelPrime f g and -g has same divisors as g.
    have h_iso : IsRelPrime f g := hcoprime.isRelPrime
    intro c hcf hcg
    apply h_iso hcf
    rw [show g = -(-g) from (neg_neg g).symm]
    exact dvd_neg.mpr hcg

/-- `lurothQ` is irreducible in `F[X][X]`. -/
private lemma lurothQ_irreducible
    {f g : F[X]} (hg : g ≠ 0) (hcoprime : IsCoprime f g) :
    Irreducible (lurothQ f g) := by
  -- lurothQ = swapPP (lurothQ'), and swapPP is an iso, so preserves irreducibility.
  rw [← swapPP_lurothQ' f g]
  -- We need: Irreducible (lurothQ' f g) → Irreducible (swapPP F (lurothQ' f g)).
  -- Use the iso property: swapPPequiv preserves irreducibility.
  have h := lurothQ'_irreducible hg hcoprime
  have heq : swapPP F (lurothQ' f g) = swapPPequiv F (lurothQ' f g) := rfl
  rw [heq]
  -- For e : A ≃* B and a : A: Irreducible (e a) ↔ Irreducible a.
  exact (MulEquiv.irreducible_iff (swapPPequiv F).toMulEquiv).mpr h

/-- The map `lurothQ.map (algebraMap F[X] (RatFunc F))` equals
`f.map (algMap F (RatFunc F)) - C(RatFunc.X) * g.map (algMap F (RatFunc F))`. -/
private lemma lurothQ_map_to_ratFunc (f g : F[X]) :
    (lurothQ f g).map (algebraMap F[X] (RatFunc F)) =
      f.map (algebraMap F (RatFunc F)) -
        Polynomial.C (RatFunc.X : RatFunc F) * g.map (algebraMap F (RatFunc F)) := by
  classical
  unfold lurothQ
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      Polynomial.map_map]
  have h1 : ((algebraMap F[X] (RatFunc F)).comp (Polynomial.C : F →+* F[X])) =
      algebraMap F (RatFunc F) := by
    ext c
    simp
  rw [h1]
  -- Now the goal: f.map (algMap F (RatFunc F)) - C (algMap F[X] (RatFunc F) X) * g.map (algMap F (RatFunc F))
  --             = f.map (algMap F (RatFunc F)) - C RatFunc.X * g.map (algMap F (RatFunc F))
  rw [show (algebraMap F[X] (RatFunc F)) Polynomial.X = (RatFunc.X : RatFunc F) from
    RatFunc.algebraMap_X (K := F)]

/-- `lurothQ` is non-zero whenever `g ≠ 0`. -/
private lemma lurothQ_ne_zero'
    {f g : F[X]} (hg : g ≠ 0) :
    lurothQ f g ≠ 0 := by
  classical
  intro hQ
  -- The "Y-coefficient 0" of lurothQ is C(f.coeff 0) - X * C(g.coeff 0).
  -- If g ≠ 0, look at the coefficient at Y^(g.natDegree): C(f.coeff (g.natDegree)) - X * C(g.leadingCoeff).
  -- Since C(g.leadingCoeff) ≠ 0, the coefficient is a nonzero polynomial in F[X] (degree 1 in X-direction).
  have hg_lc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  -- Compute (lurothQ f g).coeff (g.natDegree)
  have hcoeff : (lurothQ f g).coeff g.natDegree =
      Polynomial.C (f.coeff g.natDegree) - Polynomial.X * Polynomial.C g.leadingCoeff := by
    unfold lurothQ
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
               Polynomial.coeff_map]
    rfl
  have hne : (Polynomial.C (f.coeff g.natDegree) -
      Polynomial.X * Polynomial.C g.leadingCoeff : F[X]) ≠ 0 := by
    intro h0
    have hCg_ne : (Polynomial.C g.leadingCoeff : F[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hg_lc
    have h_deg_X_Cg : (Polynomial.X * Polynomial.C g.leadingCoeff : F[X]).degree = 1 := by
      rw [show Polynomial.X * Polynomial.C g.leadingCoeff =
          Polynomial.monomial 1 g.leadingCoeff from by
        rw [Polynomial.X_mul, ← Polynomial.C_mul_X_pow_eq_monomial]; ring]
      rw [Polynomial.degree_monomial 1 hg_lc]; rfl
    have h_deg_Cf : (Polynomial.C (f.coeff g.natDegree) : F[X]).degree ≤ 0 :=
      Polynomial.degree_C_le
    have h_lt : (Polynomial.C (f.coeff g.natDegree) : F[X]).degree <
        (Polynomial.X * Polynomial.C g.leadingCoeff : F[X]).degree := by
      rw [h_deg_X_Cg]
      exact lt_of_le_of_lt h_deg_Cf (by decide)
    have h_deg : (Polynomial.C (f.coeff g.natDegree) -
        Polynomial.X * Polynomial.C g.leadingCoeff : F[X]).degree = 1 := by
      rw [Polynomial.degree_sub_eq_right_of_degree_lt h_lt, h_deg_X_Cg]
    rw [h0, Polynomial.degree_zero] at h_deg
    exact (by decide : (⊥ : WithBot ℕ) ≠ 1) h_deg
  rw [hQ, Polynomial.coeff_zero] at hcoeff
  exact hne hcoeff.symm

/-- The natDegree of `lurothQ` equals `max f.natDegree g.natDegree`. -/
private lemma lurothQ_natDegree_eq
    {f g : F[X]} (hg : g ≠ 0) :
    (lurothQ f g).natDegree = max f.natDegree g.natDegree := by
  classical
  unfold lurothQ
  set fY := f.map (Polynomial.C : F →+* F[X])
  set gY := g.map (Polynomial.C : F →+* F[X])
  have hfY_deg : fY.natDegree = f.natDegree := Polynomial.natDegree_map _
  have hgY_deg : gY.natDegree = g.natDegree := Polynomial.natDegree_map _
  have hX_ne : (Polynomial.X : F[X]) ≠ 0 := Polynomial.X_ne_zero
  have hCgY_deg : (Polynomial.C (Polynomial.X : F[X]) * gY).natDegree = g.natDegree := by
    rw [Polynomial.natDegree_C_mul hX_ne, hgY_deg]
  rcases lt_trichotomy f.natDegree g.natDegree with hlt | heq | hgt
  · rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · rw [Polynomial.natDegree_neg, hCgY_deg]
      exact (max_eq_right_of_lt hlt).symm
    · rw [Polynomial.natDegree_neg, hCgY_deg, hfY_deg]
      exact hlt
  · -- Equal degree case: leading coefs are constants vs constants*X, can't cancel.
    have hglc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    have h_le : (fY - Polynomial.C (Polynomial.X : F[X]) * gY).natDegree ≤ f.natDegree := by
      have := Polynomial.natDegree_sub_le fY (Polynomial.C (Polynomial.X : F[X]) * gY)
      rw [hfY_deg, hCgY_deg, ← heq, max_self] at this
      exact this
    have hcoeff_fY : fY.coeff f.natDegree = Polynomial.C f.leadingCoeff := by
      show (Polynomial.map Polynomial.C f).coeff f.natDegree = _
      rw [Polynomial.coeff_map]
      rfl
    have hcoeff_CgY :
        (Polynomial.C (Polynomial.X : F[X]) * gY).coeff f.natDegree =
          (Polynomial.X : F[X]) * Polynomial.C g.leadingCoeff := by
      rw [Polynomial.coeff_C_mul]
      show (Polynomial.X : F[X]) * (Polynomial.map Polynomial.C g).coeff f.natDegree = _
      rw [Polynomial.coeff_map, heq]
      rfl
    have hcoeff_diff :
        (fY - Polynomial.C (Polynomial.X : F[X]) * gY).coeff f.natDegree =
          Polynomial.C f.leadingCoeff -
            (Polynomial.X : F[X]) * Polynomial.C g.leadingCoeff := by
      rw [Polynomial.coeff_sub, hcoeff_fY, hcoeff_CgY]
    have hcoeff_ne :
        (fY - Polynomial.C (Polynomial.X : F[X]) * gY).coeff f.natDegree ≠ 0 := by
      rw [hcoeff_diff]
      intro h0
      have h_deg_X_Cg : ((Polynomial.X : F[X]) * Polynomial.C g.leadingCoeff).degree = 1 := by
        rw [show (Polynomial.X : F[X]) * Polynomial.C g.leadingCoeff =
            Polynomial.monomial 1 g.leadingCoeff from by
          rw [Polynomial.X_mul, ← Polynomial.C_mul_X_pow_eq_monomial]; ring]
        rw [Polynomial.degree_monomial 1 hglc_ne]; rfl
      have h_deg_Cf : (Polynomial.C f.leadingCoeff : F[X]).degree ≤ 0 := Polynomial.degree_C_le
      have h_lt : (Polynomial.C f.leadingCoeff : F[X]).degree <
          ((Polynomial.X : F[X]) * Polynomial.C g.leadingCoeff).degree := by
        rw [h_deg_X_Cg]; exact lt_of_le_of_lt h_deg_Cf (by decide)
      have h_deg : (Polynomial.C f.leadingCoeff -
          (Polynomial.X : F[X]) * Polynomial.C g.leadingCoeff : F[X]).degree = 1 := by
        rw [Polynomial.degree_sub_eq_right_of_degree_lt h_lt, h_deg_X_Cg]
      rw [h0, Polynomial.degree_zero] at h_deg
      exact (by decide : (⊥ : WithBot ℕ) ≠ 1) h_deg
    have h_ge : f.natDegree ≤ (fY - Polynomial.C (Polynomial.X : F[X]) * gY).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    have hP_deg : (fY - Polynomial.C (Polynomial.X : F[X]) * gY).natDegree =
        f.natDegree := le_antisymm h_le h_ge
    rw [hP_deg, ← heq, max_self]
  · -- f.natDegree > g.natDegree
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [hfY_deg]; exact (max_eq_left_of_lt hgt).symm
    · rw [hfY_deg, hCgY_deg]; exact hgt

/-- `lurothQ` is primitive in `F[X][X]`: any common divisor of all its coefficients is a unit. -/
private lemma lurothQ_isPrimitive
    {f g : F[X]} (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    (lurothQ f g).IsPrimitive := by
  -- An irreducible polynomial in F[X][X] is primitive when its natDegree (in Y) ≠ 0.
  apply (lurothQ_irreducible hg hcoprime).isPrimitive
  -- Need: (lurothQ f g).natDegree ≠ 0.
  intro h0
  have hQ_ne : lurothQ f g ≠ 0 := lurothQ_ne_zero' hg
  -- natDegree = 0 + ne_zero ⟹ Q = C(C a) for some a ≠ 0.
  -- But Q has the form f.map C - C(X) * g.map C; if g.natDegree ≥ 1 or g.natDegree = 0 with g ≠ 0
  -- still Q has nontrivial coeffs.
  -- Simpler: derive contradiction via lurothQ_natDegree (need to add this).
  -- Actually we need a separate lemma lurothQ_natDegree' = max f.natDegree g.natDegree, given
  -- enough hypotheses.
  -- For now: if natDegree = 0, then in particular g.natDegree = 0 and f.natDegree = 0.
  have hg_ne : g ≠ 0 := hg
  have h_g_deg_le : g.natDegree ≤ (lurothQ f g).natDegree := by
    -- The Y^{g.natDegree} coefficient of lurothQ is ≠ 0 (computed via lurothQ_ne_zero').
    -- So g.natDegree ≤ (lurothQ f g).natDegree.
    apply Polynomial.le_natDegree_of_ne_zero
    -- We need (lurothQ f g).coeff g.natDegree ≠ 0.
    have hg_lc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    have hcoeff : (lurothQ f g).coeff g.natDegree =
        Polynomial.C (f.coeff g.natDegree) - Polynomial.X * Polynomial.C g.leadingCoeff := by
      unfold lurothQ
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map]
      rfl
    rw [hcoeff]
    intro h0'
    have h_deg_eq : (Polynomial.C (f.coeff g.natDegree) -
        Polynomial.X * Polynomial.C g.leadingCoeff : F[X]).degree = 1 := by
      have h_deg_X_Cl : (Polynomial.X * Polynomial.C g.leadingCoeff : F[X]).degree = 1 := by
        rw [show Polynomial.X * Polynomial.C g.leadingCoeff =
            Polynomial.monomial 1 g.leadingCoeff from by
          rw [Polynomial.X_mul, ← Polynomial.C_mul_X_pow_eq_monomial]; ring]
        rw [Polynomial.degree_monomial 1 hg_lc]; rfl
      have h_deg_Cf : (Polynomial.C (f.coeff g.natDegree) : F[X]).degree ≤ 0 :=
        Polynomial.degree_C_le
      have h_lt : (Polynomial.C (f.coeff g.natDegree) : F[X]).degree <
          (Polynomial.X * Polynomial.C g.leadingCoeff : F[X]).degree := by
        rw [h_deg_X_Cl]
        exact lt_of_le_of_lt h_deg_Cf (by decide)
      rw [Polynomial.degree_sub_eq_right_of_degree_lt h_lt, h_deg_X_Cl]
    rw [h0', Polynomial.degree_zero] at h_deg_eq
    exact (by decide : (⊥ : WithBot ℕ) ≠ 1) h_deg_eq
  have h_f_deg_le : f.natDegree ≤ (lurothQ f g).natDegree := by
    -- The Y^{f.natDegree} coefficient also analysis. If f.natDegree > g.natDegree, the
    -- Y^{f.natDegree} coefficient is C(f.leadingCoeff) - X * C(g.coeff f.natDegree) =
    -- C(f.leadingCoeff) (if g.coeff f.natDegree = 0) or with X term. In either case ≠ 0
    -- when f.natDegree > 0.
    -- If f.natDegree = 0, the bound is trivial.
    by_cases hfd : f.natDegree = 0
    · rw [hfd]; exact Nat.zero_le _
    apply Polynomial.le_natDegree_of_ne_zero
    have hf_lc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun hf0 =>
      hfd (by rw [hf0]; simp))
    have hcoeff : (lurothQ f g).coeff f.natDegree =
        Polynomial.C f.leadingCoeff - Polynomial.X * Polynomial.C (g.coeff f.natDegree) := by
      unfold lurothQ
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map]
      rfl
    rw [hcoeff]
    intro h0'
    -- We have C(lc f) = X * C(g.coeff f.natDegree) in F[X]
    have hlhs_eq : Polynomial.C f.leadingCoeff =
        Polynomial.X * Polynomial.C (g.coeff f.natDegree) := by linear_combination h0'
    -- LHS has degree 0, RHS has degree 1 (if g.coeff f.natDegree ≠ 0) or = 0 (if it's 0).
    by_cases hgi : g.coeff f.natDegree = 0
    · rw [hgi, Polynomial.C_0, mul_zero] at hlhs_eq
      exact (Polynomial.C_ne_zero.mpr hf_lc) hlhs_eq
    · have h_lhs_deg : (Polynomial.C f.leadingCoeff : F[X]).degree = 0 :=
        Polynomial.degree_C hf_lc
      have h_rhs_deg : (Polynomial.X * Polynomial.C (g.coeff f.natDegree) : F[X]).degree = 1 := by
        rw [show Polynomial.X * Polynomial.C (g.coeff f.natDegree) =
            Polynomial.monomial 1 (g.coeff f.natDegree) from by
          rw [Polynomial.X_mul, ← Polynomial.C_mul_X_pow_eq_monomial]; ring]
        rw [Polynomial.degree_monomial 1 hgi]; rfl
      rw [hlhs_eq] at h_lhs_deg
      rw [h_rhs_deg] at h_lhs_deg
      exact (by decide : (1 : WithBot ℕ) ≠ 0) h_lhs_deg
  rw [h0] at h_g_deg_le h_f_deg_le
  exact hfg ⟨Nat.le_zero.mp h_f_deg_le, Nat.le_zero.mp h_g_deg_le⟩

/-- The image of `lurothQ` under the fraction-field map is irreducible in `(RatFunc F)[X]`. -/
private lemma lurothQ_map_irreducible
    {f g : F[X]} (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    Irreducible ((lurothQ f g).map (algebraMap F[X] (RatFunc F))) := by
  have hp := lurothQ_isPrimitive hg hcoprime hfg
  exact (hp.irreducible_iff_irreducible_map_fraction_map).mp (lurothQ_irreducible hg hcoprime)

/-- The "rational" candidate polynomial `(RatFunc F)[X]` corresponding to lurothP via Kiso. -/
private noncomputable def lurothP_rat (f g : F[X]) : (RatFunc F)[X] :=
  f.map (algebraMap F (RatFunc F)) -
    Polynomial.C (RatFunc.X : RatFunc F) * g.map (algebraMap F (RatFunc F))

/-- `lurothP_rat` is irreducible (it's the image of `lurothQ` under fraction-field map). -/
private lemma lurothP_rat_irreducible
    {f g : F[X]} (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    Irreducible (lurothP_rat f g) := by
  unfold lurothP_rat
  rw [← lurothQ_map_to_ratFunc]
  exact lurothQ_map_irreducible hg hcoprime hfg

/-! ### The algebra equivalence `RatFunc F ≃ₐ[F] F⟮f/g⟯`

Since `f/g` is transcendental over `F` (because `f, g` are coprime and not both constants),
the F-algebra hom `F[X] →ₐ[F] F⟮f/g⟯` sending `Polynomial.X ↦ ⟨f/g⟩` is injective. It extends
to a hom from `RatFunc F`, which is bijective onto `F⟮f/g⟯`. -/

/-- The element `α = f/g` viewed in `K = F⟮f/g⟯`. -/
private noncomputable def lurothα (f g : F[X]) : F⟮(f : RatFunc F) / g⟯ :=
  ⟨(f : RatFunc F) / g, IntermediateField.mem_adjoin_simple_self _ _⟩

private lemma lurothα_val (f g : F[X]) :
    ((lurothα f g) : RatFunc F) = (f : RatFunc F) / g := rfl

/-- `α = f/g` is transcendental over `F`, given `f, g` coprime and not both constants.

The proof uses the irreducibility of `lurothQ.map(algMap F[X] (RatFunc F))` in `(RatFunc F)[X]`:
suppose `p(α) = 0` for some `p ≠ 0`. Then in `(RatFunc F)`, the polynomial
`f.map - C α' * g.map` (with `α' = f/g`) annihilates RatFunc.X. Combined with the irreducibility
already established, we get a degree contradiction. -/
private lemma lurothα_transcendental
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    Transcendental F (lurothα f g) := by
  classical
  -- A polynomial p(X) over F satisfies `p(f/g) = 0` in RatFunc F iff `g^d * p(f/g) = 0`
  -- where d = p.natDegree. Multiplying out, this is equivalent to `∑ p_i f^i g^(d-i) = 0` in F[X].
  rw [Transcendental, IsAlgebraic, not_exists]
  intro p hp_full
  obtain ⟨hp_ne, hp_eq⟩ := hp_full
  -- Project: aeval (f/g) p = 0 in RatFunc F.
  have hα_val_eq : ((lurothα f g) : RatFunc F) = (f : RatFunc F) / g := rfl
  have hg' : (g : RatFunc F) ≠ 0 := fun h0 =>
    hg ((IsFractionRing.to_map_eq_zero_iff (R := F[X]) (K := RatFunc F)).1 h0)
  have heq_R : (Polynomial.aeval ((f : RatFunc F) / g)) p = 0 := by
    have key :
        (algebraMap (F⟮(f : RatFunc F) / g⟯) (RatFunc F))
          (Polynomial.aeval (lurothα f g) p) =
        Polynomial.aeval ((algebraMap (F⟮(f : RatFunc F) / g⟯) (RatFunc F))
          (lurothα f g)) p := by
      exact (Polynomial.aeval_algebraMap_apply _ _ _).symm
    have hα : (algebraMap (F⟮(f : RatFunc F) / g⟯) (RatFunc F)) (lurothα f g) =
        (f : RatFunc F) / g := rfl
    rw [hα] at key
    rw [hp_eq, map_zero] at key
    exact key.symm
  -- Multiply through by g^d to clear denominators.
  set d := p.natDegree with hd_def
  set h_num : F[X] := ∑ i ∈ Finset.range (d + 1),
    Polynomial.C (p.coeff i) * f^i * g^(d - i) with h_num_def
  -- Key identity: (g^d) * p.aeval(f/g) = (algMap F[X] RatFunc F) h_num.
  have h_num_eq_zero : h_num = 0 := by
    have h_eq :
        (algebraMap F[X] (RatFunc F)) h_num =
          (g : RatFunc F)^d * Polynomial.aeval ((f : RatFunc F) / g) p := by
      simp only [h_num_def, map_sum]
      rw [Polynomial.aeval_eq_sum_range (p := p) ((f : RatFunc F) / g),
          Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hd_split : d = i + (d - i) := (Nat.add_sub_cancel' (Nat.le_of_lt_succ hi)).symm
      have hCcoeff : (algebraMap F[X] (RatFunc F)) (Polynomial.C (p.coeff i)) =
          (algebraMap F (RatFunc F)) (p.coeff i) := by
        rw [show Polynomial.C (p.coeff i) = (algebraMap F F[X]) (p.coeff i) from rfl,
            ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
      have hCalg :
          (algebraMap F[X] (RatFunc F)) (Polynomial.C (p.coeff i) * f^i * g^(d - i)) =
          (algebraMap F (RatFunc F)) (p.coeff i) * (f : RatFunc F)^i *
            (g : RatFunc F)^(d - i) := by
        rw [map_mul, map_mul, map_pow, map_pow, hCcoeff]
        rfl
      rw [hCalg]
      -- Goal: alg(p_i) * f^i * g^(d-i) = g^d * (p_i • (f/g)^i)
      rw [div_pow, Algebra.smul_def]
      have hi_le : i ≤ d := Nat.le_of_lt_succ hi
      have hg_pow_split : (g : RatFunc F)^d = (g : RatFunc F)^i * (g : RatFunc F)^(d - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]
      rw [hg_pow_split]
      field_simp
    rw [heq_R, mul_zero] at h_eq
    exact (IsFractionRing.to_map_eq_zero_iff (R := F[X]) (K := RatFunc F)).1 h_eq
  -- Now h_num = 0. Reduce mod g to get a constraint on `lc p` and `f^d`.
  -- h_num mod g = p.coeff d * f^d (other terms have g as factor).
  -- Symmetrically, h_num mod f = p.coeff 0 * g^d.
  -- We use IsCoprime f g + hfg to derive contradiction.
  have hLcp : p.coeff d ≠ 0 := by
    rw [hd_def]; exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  -- Strategy: WLOG p.coeff 0 ≠ 0 (otherwise factor out X^k from p, since aeval (f/g) (X * p') = 0
  -- implies aeval p' = 0 because f/g ≠ 0).
  -- Show: g ∣ (C(p.coeff d) * f^d) in F[X].
  have h_g_dvd_lcp_fd : g ∣ Polynomial.C (p.coeff d) * f^d := by
    -- h_num mod g: only the i = d term survives (g^0). So h_num ≡ C(p.coeff d) * f^d (mod g).
    have h_split : Polynomial.C (p.coeff d) * f^d = h_num - ∑ i ∈ Finset.range d,
        Polynomial.C (p.coeff i) * f^i * g^(d - i) := by
      rw [h_num_def]
      rw [Finset.sum_range_succ]
      simp
    rw [h_split]
    have h_dvd_sum : g ∣ ∑ i ∈ Finset.range d, Polynomial.C (p.coeff i) * f^i * g^(d - i) := by
      apply Finset.dvd_sum
      intro i hi
      rw [Finset.mem_range] at hi
      have hd_minus_i_ne : d - i ≠ 0 := by omega
      have hg_dvd : g ∣ g^(d - i) := dvd_pow_self g hd_minus_i_ne
      exact hg_dvd.mul_left _
    rw [h_num_eq_zero, zero_sub]
    exact h_dvd_sum.neg_right
  -- IsCoprime f g implies IsCoprime f^d g.
  have hcoprime_fd : IsCoprime (f^d) g := hcoprime.pow_left
  have h_g_dvd_lcpC : g ∣ Polynomial.C (p.coeff d) :=
    hcoprime_fd.symm.dvd_of_dvd_mul_right h_g_dvd_lcp_fd
  -- C(p.coeff d) is a unit in F[X] (since p.coeff d ≠ 0). So g divides a unit, hence g is a unit.
  have hCpd_unit : IsUnit (Polynomial.C (p.coeff d)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hLcp)
  have hg_unit : IsUnit g := isUnit_of_dvd_unit h_g_dvd_lcpC hCpd_unit
  have hg_deg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hg_unit
  -- Symmetrically: show f ∣ (p.coeff 0 * g^d), then deduce f is unit. But we need p.coeff 0 ≠ 0.
  -- WLOG (after dividing by X^k), so let's just iterate a bit.
  -- Actually, let's use: p factors as X^k * p' with p'.coeff 0 ≠ 0. Then aeval (f/g) (X^k * p') = 0
  -- and (f/g)^k ≠ 0, so aeval (f/g) p' = 0. Replace p with p'.
  -- For now, let's just say: if g is unit, then f.natDegree must be 0 by hfg.
  -- Symmetric mod-f argument requires p.coeff_at_smallest ≠ 0. We extract X^m factor from p.
  -- Specifically, let m = min support of p. Then p = X^m * p' where p'.coeff 0 ≠ 0.
  -- aeval (f/g) p = (f/g)^m * aeval (f/g) p' = 0 implies aeval (f/g) p' = 0 (since f/g ≠ 0).
  -- We then redo the mod-f argument with p'.
  set m := p.support.min' (Polynomial.support_nonempty.mpr hp_ne) with hm_def
  have hm_mem : m ∈ p.support := p.support.min'_mem _
  have hpm_ne : p.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm_mem
  have hm_le_d : m ≤ d := by
    rw [hd_def]
    exact Polynomial.le_natDegree_of_ne_zero hpm_ne
  have hp_zero_below : ∀ i < m, p.coeff i = 0 := by
    intro i hi
    by_contra hi_ne
    have him : i ∈ p.support := Polynomial.mem_support_iff.mpr hi_ne
    have : m ≤ i := p.support.min'_le _ him
    omega
  -- Factor f^m from h_num. h_num = f^m * h_num' where
  -- h_num' = ∑_{i ∈ [m, d]} C(p_i) * f^(i - m) * g^(d - i).
  set h_num' : F[X] := ∑ i ∈ Finset.Ico m (d + 1),
    Polynomial.C (p.coeff i) * f^(i - m) * g^(d - i) with h_num'_def
  have h_num_factor : h_num = f^m * h_num' := by
    rw [h_num_def, h_num'_def, Finset.mul_sum]
    rw [show Finset.range (d + 1) =
      (Finset.range m) ∪ (Finset.Ico m (d + 1)) from by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega]
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun x hx hx' => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hx hx'; omega)]
    rw [show ∑ x ∈ Finset.range m, Polynomial.C (p.coeff x) * f^x * g^(d - x) = 0 from by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      rw [hp_zero_below x hx, Polynomial.C_0]; ring]
    rw [zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [show f^m * (Polynomial.C (p.coeff i) * f^(i - m) * g^(d - i)) =
      Polynomial.C (p.coeff i) * (f^m * f^(i - m)) * g^(d - i) from by ring]
    rw [← pow_add, show m + (i - m) = i from by omega]
  have hf_pow_ne : f^m ≠ 0 := pow_ne_zero _ hf
  have h_num'_eq_zero : h_num' = 0 := by
    have hh := h_num_factor
    rw [h_num_eq_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hf_pow_ne
  -- mod f: h_num' ≡ C(p.coeff m) * g^(d - m).
  have h_f_dvd : f ∣ Polynomial.C (p.coeff m) * g^(d - m) := by
    have h_split : Polynomial.C (p.coeff m) * g^(d - m) =
        h_num' - ∑ i ∈ Finset.Ico (m + 1) (d + 1),
        Polynomial.C (p.coeff i) * f^(i - m) * g^(d - i) := by
      rw [h_num'_def]
      rw [show Finset.Ico m (d + 1) = {m} ∪ Finset.Ico (m + 1) (d + 1) from by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega]
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun x hx hx' => by
        simp only [Finset.mem_singleton] at hx
        simp only [Finset.mem_Ico] at hx'; omega)]
      rw [Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one]
      ring
    rw [h_split]
    have h_dvd_sum : f ∣ ∑ i ∈ Finset.Ico (m + 1) (d + 1),
        Polynomial.C (p.coeff i) * f^(i - m) * g^(d - i) := by
      apply Finset.dvd_sum
      intro i hi
      rw [Finset.mem_Ico] at hi
      have him : i - m ≠ 0 := by omega
      have hf_dvd : f ∣ f^(i - m) := dvd_pow_self f him
      exact (hf_dvd.mul_left (Polynomial.C (p.coeff i))).mul_right (g^(d - i))
    rw [h_num'_eq_zero, zero_sub]
    exact h_dvd_sum.neg_right
  have hcoprime_gn : IsCoprime f (g^(d - m)) := hcoprime.pow_right
  have h_f_dvd_pmC : f ∣ Polynomial.C (p.coeff m) :=
    hcoprime_gn.dvd_of_dvd_mul_right h_f_dvd
  have hCpm_unit : IsUnit (Polynomial.C (p.coeff m)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hpm_ne)
  have hf_unit : IsUnit f := isUnit_of_dvd_unit h_f_dvd_pmC hCpm_unit
  have hf_deg0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hf_unit
  exact hfg ⟨hf_deg0, hg_deg0⟩

/-- `aeval α : F[X] →ₐ[F] K` is injective when α is transcendental. -/
private lemma lurothα_aeval_injective
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    Function.Injective (Polynomial.aeval (lurothα f g) :
      F[X] →ₐ[F] F⟮(f : RatFunc F) / g⟯) :=
  (transcendental_iff_injective).mp (lurothα_transcendental hf hg hcoprime hfg)

/-- The lift from `RatFunc F` to `K = F⟮f/g⟯`. -/
private noncomputable def lurothLift
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    RatFunc F →ₐ[F] F⟮(f : RatFunc F) / g⟯ :=
  IsFractionRing.liftAlgHom (A := F[X]) (K := RatFunc F)
    (g := (Polynomial.aeval (lurothα f g)))
    (lurothα_aeval_injective hf hg hcoprime hfg)

/-- The lift sends `RatFunc.X` to `α = f/g`. -/
private lemma lurothLift_X
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    lurothLift hf hg hcoprime hfg (RatFunc.X : RatFunc F) = lurothα f g := by
  unfold lurothLift
  rw [show (RatFunc.X : RatFunc F) = (algebraMap F[X] (RatFunc F)) Polynomial.X from
    (RatFunc.algebraMap_X (K := F)).symm]
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact Polynomial.aeval_X _

/-- The algebra equivalence `Kiso : RatFunc F ≃ₐ[F] F⟮f/g⟯` extending `aeval α`. -/
private noncomputable def Kiso
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    RatFunc F ≃ₐ[F] F⟮(f : RatFunc F) / g⟯ := by
  classical
  set lift := lurothLift hf hg hcoprime hfg with lift_def
  have h_lift_inj : Function.Injective lift := lift.toRingHom.injective
  have h_lift_α : lift (RatFunc.X : RatFunc F) = lurothα f g :=
    lurothLift_X hf hg hcoprime hfg
  -- Surjectivity: image contains α and F, hence ⊇ F⟮α⟯ = K = ⊤.
  have h_lift_surj : Function.Surjective lift := by
    rw [← AlgHom.fieldRange_eq_top]
    apply top_le_iff.mp
    -- ⊤ ≤ lift.fieldRange. Use that K is generated by α: ⊤ = adjoin F {α}.
    have h_top_eq : (⊤ : IntermediateField F (F⟮(f : RatFunc F) / g⟯)) =
        IntermediateField.adjoin F {lurothα f g} := by
      symm
      rw [eq_top_iff]
      intro x _
      have hx_val : x.val ∈ F⟮((f : RatFunc F) / g)⟯ := x.property
      rw [mem_adjoin_simple_iff (F := F) (α := lurothα f g)]
      have hx_decomp := (mem_adjoin_simple_iff (F := F)
        (α := (f : RatFunc F) / g) x.val).mp hx_val
      obtain ⟨p, q, hpq⟩ := hx_decomp
      have alg_aeval : ∀ r : F[X],
          (algebraMap (F⟮(f : RatFunc F) / g⟯) (RatFunc F))
            (Polynomial.aeval (lurothα f g) r) =
          Polynomial.aeval ((f : RatFunc F) / g) r := fun r => by
        -- aeval_algebraMap_apply: aeval (algMap A B x) p = algMap A B (aeval x p)
        -- Take .symm: algMap A B (aeval x p) = aeval (algMap A B x) p, with x = α, B = RatFunc F
        -- Then algMap K (RatFunc F) α = f/g (rfl).
        exact (Polynomial.aeval_algebraMap_apply (B := RatFunc F) (lurothα f g) r).symm
      refine ⟨p, q, ?_⟩
      apply Subtype.ext
      show x.val = ((Polynomial.aeval (lurothα f g) p : F⟮(f : RatFunc F) / g⟯)
            / (Polynomial.aeval (lurothα f g) q : F⟮(f : RatFunc F) / g⟯)).val
      rw [show ((Polynomial.aeval (lurothα f g) p : F⟮(f : RatFunc F) / g⟯)
            / (Polynomial.aeval (lurothα f g) q : F⟮(f : RatFunc F) / g⟯)).val =
        (algebraMap (F⟮(f : RatFunc F) / g⟯) (RatFunc F)) (Polynomial.aeval (lurothα f g) p) /
        (algebraMap (F⟮(f : RatFunc F) / g⟯) (RatFunc F)) (Polynomial.aeval (lurothα f g) q) from by
        rfl]
      rw [alg_aeval p, alg_aeval q, hpq]
    rw [h_top_eq]
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    rw [hy]
    exact ⟨RatFunc.X, h_lift_α⟩
  exact AlgEquiv.ofBijective lift ⟨h_lift_inj, h_lift_surj⟩

/-- `Kiso.symm` sends `α = ⟨f/g, _⟩` to `RatFunc.X`. -/
private lemma Kiso_symm_α
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    (Kiso hf hg hcoprime hfg).symm (lurothα f g) = (RatFunc.X : RatFunc F) := by
  classical
  unfold Kiso
  -- Kiso = AlgEquiv.ofBijective lift ⟨..., ...⟩ in `by ... exact ...` block.
  -- Kiso.symm.apply x = (the unique y such that lift y = x)
  -- We have lurothLift_X: lift (RatFunc.X) = α, so Kiso.symm α = RatFunc.X.
  have hα := lurothLift_X hf hg hcoprime hfg
  -- AlgEquiv.symm_apply_eq: e.symm a = b ↔ a = e b
  rw [AlgEquiv.symm_apply_eq]
  exact hα.symm

/-- `lurothP.map(Kiso.symm.toRingHom) = lurothP_rat`. -/
private lemma lurothP_map_Kiso_symm
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    (lurothP F⟮(f : RatFunc F) / g⟯ f g (lurothα f g)).map
        ((Kiso hf hg hcoprime hfg).symm.toRingHom) = lurothP_rat f g := by
  classical
  unfold lurothP lurothP_rat
  set ψ := (Kiso hf hg hcoprime hfg).symm.toRingHom with hψ_def
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      Polynomial.map_map]
  congr 1
  · -- f.map(ψ ∘ algMap F K) = f.map(algMap F (RatFunc F))
    -- ψ ∘ algMap F K = algMap F (RatFunc F) since ψ is F-algebra hom.
    have h1 : ψ.comp (algebraMap F (F⟮(f : RatFunc F) / g⟯)) =
        algebraMap F (RatFunc F) := by
      ext c
      show ((Kiso hf hg hcoprime hfg).symm) (algebraMap F (F⟮(f : RatFunc F) / g⟯) c) =
        algebraMap F (RatFunc F) c
      rw [AlgEquiv.commutes]
    rw [h1]
  · -- C(ψ α) = C(RatFunc.X) and g.map (ψ ∘ algMap) = g.map (algMap F (RatFunc F))
    congr 1
    · -- C ((Kiso ...).symm.toRingHom (lurothα f g)) = C (RatFunc.X)
      congr 1
      show (Kiso hf hg hcoprime hfg).symm (lurothα f g) = (RatFunc.X : RatFunc F)
      exact Kiso_symm_α hf hg hcoprime hfg
    · have h1 : ψ.comp (algebraMap F (F⟮(f : RatFunc F) / g⟯)) =
          algebraMap F (RatFunc F) := by
        ext c
        show ((Kiso hf hg hcoprime hfg).symm) (algebraMap F (F⟮(f : RatFunc F) / g⟯) c) =
          algebraMap F (RatFunc F) c
        rw [AlgEquiv.commutes]
      rw [h1]

/-- The minpoly K X has natDegree at least max f g, by transferring irreducibility of lurothP_rat. -/
private lemma le_natDegree_minpoly_ratFunc_X
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    max f.natDegree g.natDegree ≤
      (minpoly F⟮(f : RatFunc F) / g⟯ (RatFunc.X : RatFunc F)).natDegree := by
  classical
  set K := F⟮(f : RatFunc F) / g⟯
  set α : K := lurothα f g
  set P : K[X] := lurothP K f g α with hP_def
  -- minpoly K RatFunc.X divides P (since aeval RatFunc.X P = 0).
  have hP_root : P.aeval (RatFunc.X : RatFunc F) = 0 := aeval_lurothP_X f g hg
  have hP_ne : P ≠ 0 := lurothP_ne_zero hf hg hcoprime hfg
  -- Need integrality of RatFunc.X over K.
  set c : K := P.leadingCoeff⁻¹
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hc_ne : c ≠ 0 := inv_ne_zero hlc
  set Q : K[X] := Polynomial.C c * P
  have hQ_monic : Q.Monic := by
    show (Polynomial.C c * P).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    simp [c, inv_mul_cancel₀ hlc]
  have hQ_root : Q.aeval (RatFunc.X : RatFunc F) = 0 := by
    simp [Q, hP_root]
  have hint : IsIntegral K (RatFunc.X : RatFunc F) := ⟨Q, hQ_monic, hQ_root⟩
  have hmp_dvd_P : (minpoly K (RatFunc.X : RatFunc F)) ∣ P :=
    minpoly.dvd K _ hP_root
  -- Now map both to (RatFunc F)[X] via Kiso.symm.
  set ψ := (Kiso hf hg hcoprime hfg).symm.toRingHom with hψ_def
  set ψAlg := (Kiso hf hg hcoprime hfg).symm with hψAlg_def
  have hψ_inj : Function.Injective ψ := ψAlg.injective
  -- minpoly.map and P.map
  set M := (minpoly K (RatFunc.X : RatFunc F)).map ψ with hM_def
  set P' := P.map ψ with hP'_def
  have hM_dvd_P' : M ∣ P' := Polynomial.map_dvd ψ hmp_dvd_P
  -- P' = lurothP_rat
  have hP'_eq : P' = lurothP_rat f g := lurothP_map_Kiso_symm hf hg hcoprime hfg
  -- M is irreducible (minpoly is irreducible for integral elements, mapped via ring iso preserves irred).
  have hmp_irr : Irreducible (minpoly K (RatFunc.X : RatFunc F)) := minpoly.irreducible hint
  have hM_irr : Irreducible M := by
    rw [hM_def]
    rw [show (minpoly K (RatFunc.X : RatFunc F)).map ψ =
      Polynomial.mapAlgEquiv ψAlg (minpoly K (RatFunc.X : RatFunc F)) from by
      rw [Polynomial.coe_mapAlgEquiv]
      rfl]
    exact (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv ψAlg).toMulEquiv).mpr hmp_irr
  -- P' = lurothP_rat is irreducible (Gauss).
  have hP'_irr : Irreducible P' := by
    rw [hP'_eq]
    exact lurothP_rat_irreducible hg hcoprime hfg
  -- Both irreducible and M | P', so M and P' are associated.
  have hM_assoc : Associated M P' := hM_irr.associated_of_dvd hP'_irr hM_dvd_P'
  -- Hence same natDegree.
  obtain ⟨u, hu⟩ := hM_assoc
  have hM_ne : M ≠ 0 := hM_irr.ne_zero
  have hu_ne : (u : (RatFunc F)[X]) ≠ 0 := by
    intro h0
    apply hM_ne
    have : M * (u : (RatFunc F)[X]) = 0 := by rw [h0, mul_zero]
    rw [hu] at this
    rw [show P' = 0 from this] at hP'_irr
    exact absurd hP'_irr not_irreducible_zero
  have hM_deg_eq : M.natDegree = P'.natDegree := by
    rw [← hu]
    rw [Polynomial.natDegree_mul hM_ne hu_ne]
    rw [Polynomial.natDegree_eq_zero_of_isUnit u.isUnit]
    omega
  -- M.natDegree = minpoly.natDegree (since ψ is injective).
  have hM_deg : M.natDegree = (minpoly K (RatFunc.X : RatFunc F)).natDegree := by
    rw [hM_def, Polynomial.natDegree_map_eq_of_injective hψ_inj]
  -- P'.natDegree = lurothP_rat.natDegree = lurothQ.map.natDegree.
  have hP'_deg : P'.natDegree = max f.natDegree g.natDegree := by
    rw [hP'_eq]
    unfold lurothP_rat
    rw [← lurothQ_map_to_ratFunc f g]
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective F[X] (RatFunc F))]
    exact lurothQ_natDegree_eq hg
  rw [hM_deg, hP'_deg] at hM_deg_eq
  rw [← hM_deg_eq]

private lemma isIntegral_and_natDegree_minpoly_ratFunc_X
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    IsIntegral F⟮(f : RatFunc F) / g⟯ (RatFunc.X : RatFunc F) ∧
      (minpoly F⟮(f : RatFunc F) / g⟯ (RatFunc.X : RatFunc F)).natDegree =
        max f.natDegree g.natDegree := by
  classical
  set K := F⟮(f : RatFunc F) / g⟯
  set α : K := ⟨(f : RatFunc F) / g, IntermediateField.mem_adjoin_simple_self _ _⟩
  set P : K[X] := lurothP K f g α
  -- Step A: P ≠ 0 and has natDegree = max(deg f, deg g).
  have hP_ne : P ≠ 0 := lurothP_ne_zero hf hg hcoprime hfg
  have hP_deg : P.natDegree = max f.natDegree g.natDegree :=
    lurothP_natDegree hf hg hcoprime hfg
  -- Step B: aeval P RatFunc.X = 0 (already proven).
  have hP_root : P.aeval (RatFunc.X : RatFunc F) = 0 := aeval_lurothP_X f g hg
  -- Step C: monicize P to get integrality.
  set c : K := P.leadingCoeff⁻¹
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hc_ne : c ≠ 0 := inv_ne_zero hlc
  set Q : K[X] := Polynomial.C c * P
  have hQ_monic : Q.Monic := by
    show (Polynomial.C c * P).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    simp [c, inv_mul_cancel₀ hlc]
  have hQ_root : Q.aeval (RatFunc.X : RatFunc F) = 0 := by
    simp [Q, hP_root]
  have hint : IsIntegral K (RatFunc.X : RatFunc F) := ⟨Q, hQ_monic, hQ_root⟩
  refine ⟨hint, ?_⟩
  -- Step D: minpoly natDegree.
  -- ≤ : minpoly natDegree ≤ P.natDegree because P is a non-zero polynomial annihilating X.
  have hle : (minpoly K (RatFunc.X : RatFunc F)).natDegree ≤
      max f.natDegree g.natDegree := by
    have h : (minpoly K (RatFunc.X : RatFunc F)).natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ hP_root) hP_ne
    rw [hP_deg] at h
    exact h
  -- ≥ : the deep half, isolated.
  have hge : max f.natDegree g.natDegree ≤
      (minpoly K (RatFunc.X : RatFunc F)).natDegree :=
    le_natDegree_minpoly_ratFunc_X hf hg hcoprime hfg
  exact le_antisymm hle hge

end LurothAux

/--
Let $F$ be a field, and let $f, g \in F[x] \setminus \{0\}$ be relatively prime and not both
constant. Show that $F(x)$ has finite degree $d = \max(\deg(f), \deg(g))$ over its subfield $F\left
(\frac{f}{g}\right)$.
-/
theorem finrank_adjoin_dvd_eq_max_natDegree (F : Type) [Field F] (f g : F[X]) (hf : f ≠ 0)
    (hg : g ≠ 0) (hcoprime : IsCoprime f g) (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    Module.finrank F⟮(f : RatFunc F) / g⟯ (RatFunc F) = max f.natDegree g.natDegree := by
  /- Lüroth-style assembly. The deep content (irreducibility + degree of the candidate
     minimal polynomial `lurothP`) is in `isIntegral_and_natDegree_minpoly_ratFunc_X`. Here we:
       Step 2: show `F⟮α⟯⟮RatFunc.X⟯ = ⊤` (`adjoin_ratFunc_X_eq_top`),
       Step 4: combine `IntermediateField.adjoin.finrank`, `finrank_top'`, and the helper
               to conclude. -/
  classical
  obtain ⟨hint, hdeg⟩ :=
    isIntegral_and_natDegree_minpoly_ratFunc_X hf hg hcoprime hfg
  -- Step 4: `[F⟮α⟯⟮RatFunc.X⟯ : F⟮α⟯] = (minpoly F⟮α⟯ RatFunc.X).natDegree`.
  have h1 : Module.finrank (F⟮(f : RatFunc F) / g⟯)
              (F⟮(f : RatFunc F) / g⟯⟮(RatFunc.X : RatFunc F)⟯) =
            (minpoly F⟮(f : RatFunc F) / g⟯ (RatFunc.X : RatFunc F)).natDegree :=
    IntermediateField.adjoin.finrank hint
  -- Step 2: `F⟮α⟯⟮RatFunc.X⟯ = ⊤`.
  have h2 : (F⟮(f : RatFunc F) / g⟯⟮(RatFunc.X : RatFunc F)⟯ :
              IntermediateField (F⟮(f : RatFunc F) / g⟯) (RatFunc F)) = ⊤ :=
    adjoin_ratFunc_X_eq_top _
  -- Step 4 assembly: rewrite via `finrank_top'`.
  have h3 : Module.finrank (F⟮(f : RatFunc F) / g⟯) (RatFunc F) =
            Module.finrank (F⟮(f : RatFunc F) / g⟯)
              (F⟮(f : RatFunc F) / g⟯⟮(RatFunc.X : RatFunc F)⟯) := by
    rw [← IntermediateField.finrank_top' (F := F⟮(f : RatFunc F) / g⟯) (E := RatFunc F)]
    rw [← h2]
  rw [h3, h1, hdeg]
