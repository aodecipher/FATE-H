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

The remainder of the proof — Steps 1, 2, 4 of the strategy outlined in the docstring — is
fully formalized below. Of the three structural ingredients above, the first (`lurothP_natDegree`,
non-zeroness `lurothP_ne_zero`, and the upper bound on `minpoly.natDegree`) are proved.
The single remaining `sorry` lives in `le_natDegree_minpoly_ratFunc_X`: the lower bound
`max f.natDegree g.natDegree ≤ (minpoly F⟮f/g⟯ RatFunc.X).natDegree`, which is the deep
content (irreducibility of `lurothP` via Gauss's lemma). -/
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

/-- Helper: the minimum polynomial of `RatFunc.X` over `F⟮f/g⟯` has natDegree at
least `max f.natDegree g.natDegree`. This is the deep half: it requires the
irreducibility of `lurothP` (Gauss's lemma). -/
private lemma le_natDegree_minpoly_ratFunc_X
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    max f.natDegree g.natDegree ≤
      (minpoly F⟮(f : RatFunc F) / g⟯ (RatFunc.X : RatFunc F)).natDegree := by
  sorry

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
