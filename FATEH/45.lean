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

end LurothAux

/--
Let $F$ be a field, and let $f, g \in F[x] \setminus \{0\}$ be relatively prime and not both
constant. Show that $F(x)$ has finite degree $d = \max(\deg(f), \deg(g))$ over its subfield $F\left
(\frac{f}{g}\right)$.
-/
theorem finrank_adjoin_dvd_eq_max_natDegree (F : Type) [Field F] (f g : F[X]) (hf : f ≠ 0)
    (hg : g ≠ 0) (hcoprime : IsCoprime f g) (hfg : ¬(f.natDegree = 0 ∧ g.natDegree = 0)) :
    Module.finrank F⟮(f : RatFunc F) / g⟯ (RatFunc F) = max f.natDegree g.natDegree := by
  /- Mathematical proof outline (Lüroth-style):

     Let `K := F⟮α⟯` where `α := f/g ∈ RatFunc F`. We exhibit `RatFunc.X` as a root of an
     irreducible polynomial of degree `max f.natDegree g.natDegree` over `K`, namely

       P(Y) := f.map(F→K)(Y) - C(α) · g.map(F→K)(Y)
              = `lurothP F⟮α⟯ f g ⟨α, _⟩`  (defined above).

     Step 1. `RatFunc.X` is a root of `P` — proved by `aeval_lurothP_X` above.
     Step 2. `K⟮RatFunc.X⟯ = ⊤` because `RatFunc F = F(X)` and `K ⊇ F`, hence
       `K⟮X⟯ ⊇ F⟮X⟯ = ⊤` (using `IntermediateField.adjoin_eq_top_of_adjoin_eq_top`).
     Step 3. `P.natDegree = max f.natDegree g.natDegree` and `P` is irreducible in `K[Y]`.
       Irreducibility is by Gauss's lemma applied to `F[α][Y]`: viewing
       `P(Y) = f(Y) - α · g(Y) ∈ F[α, Y]`, this is *linear in α* with content 1
       (because `gcd(f, g) = 1`), hence irreducible in `F[Y, α]`. Passing to fractions,
       it remains irreducible in `F(α)[Y] = K[Y]`. The degree calculation follows from
       `α ∉ F` (using transcendence of `α` over `F`, since `max(deg f, deg g) > 0` and
       `gcd(f, g) = 1` implies `α := f/g` is non-constant).
     Step 4. By `IntermediateField.adjoin.finrank` applied to `RatFunc.X` over `K`,
       `[K⟮X⟯ : K] = (minpoly K X).natDegree`. Since `P` is monic up to a unit and
       irreducible with root `X`, `minpoly K X` divides `P` and equals `P` up to a unit;
       so their natDegrees agree. Combined with `K⟮X⟯ = ⊤` (Step 2), we get
       `Module.finrank K (RatFunc F) = P.natDegree = max f.natDegree g.natDegree`.

     Step 3 (irreducibility via Gauss's lemma) is the deep subproblem; full Lean
     formalization is out of scope of the present attempt and remains as a single
     `sorry`. The mathematical content of Step 1 is verified above
     (`aeval_lurothP_X`). -/
  sorry
