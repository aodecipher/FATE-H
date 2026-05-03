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

/-- Step 3 + integrality (the deep content, isolated):

When `f, g ∈ F[X]` are non-zero, coprime, and not both constant, the element `RatFunc.X`
is integral over `F⟮f/g⟯`, and the natDegree of its minimal polynomial is
`max f.natDegree g.natDegree`.

The full proof bundles together:
* `lurothP` has natDegree `max f.natDegree g.natDegree` (a leading-coefficient case
  analysis using transcendence of `f/g` over `F`);
* `lurothP` is irreducible in `F⟮f/g⟯[Y]` (Gauss's lemma transfer between `F[Y][α]` and
  `F(α)[Y]`, using `IsPrimitive.irreducible_iff_irreducible_map_fraction_map`);
* therefore `lurothP` and `minpoly F⟮f/g⟯ RatFunc.X` are associated, so they share natDegree.

This is the *only* `sorry` remaining in this file. The remainder of the proof — Steps 1, 2, 4
of the strategy outlined in the docstring — is fully formalized below. -/
private lemma isIntegral_and_natDegree_minpoly_ratFunc_X
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hcoprime : IsCoprime f g)
    (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    IsIntegral F⟮(f : RatFunc F) / g⟯ (RatFunc.X : RatFunc F) ∧
      (minpoly F⟮(f : RatFunc F) / g⟯ (RatFunc.X : RatFunc F)).natDegree =
        max f.natDegree g.natDegree := by
  sorry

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
