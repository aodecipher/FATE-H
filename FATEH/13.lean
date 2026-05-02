import Mathlib

open Matrix

namespace Sylow_GL2

/-- The unipotent generator `!![1,1;0,1]` in `GL (Fin 2) (ZMod p)`. -/
private noncomputable def u (p : ℕ) [Fact p.Prime] : GL (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.upperRightHom (1 : ZMod p)

/-- The image of `upperRightHom` in `GL (Fin 2) (ZMod p)`. -/
private noncomputable def U (p : ℕ) [Fact p.Prime] : Subgroup (GL (Fin 2) (ZMod p)) :=
  (Matrix.GeneralLinearGroup.upperRightHom (R := ZMod p)).toMonoidHom.range

private lemma mem_U_iff (p : ℕ) [Fact p.Prime] (g : GL (Fin 2) (ZMod p)) :
    g ∈ U p ↔ ∃ x : ZMod p, Matrix.GeneralLinearGroup.upperRightHom x = g := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.toAdd, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨Multiplicative.ofAdd x, hx⟩

/-- Order of `u` is `p`. -/
private lemma orderOf_u (p : ℕ) [Fact p.Prime] : orderOf (u p) = p := by
  have hu : u p =
      Matrix.GeneralLinearGroup.upperRightHom.toMonoidHom (Multiplicative.ofAdd (1 : ZMod p)) := rfl
  rw [hu, orderOf_injective _ (by
        intro x y hxy
        simpa [AddChar.toMonoidHom_apply] using
          Matrix.GeneralLinearGroup.injective_upperRightHom hxy)]
  simpa using ZMod.addOrderOf_one p

/-- Cardinality of `U` is `p`. -/
private lemma card_U (p : ℕ) [Fact p.Prime] : Nat.card (U p) = p := by
  haveI hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [U]
  have hf_inj : Function.Injective
      (Matrix.GeneralLinearGroup.upperRightHom (R := ZMod p)).toMonoidHom := by
    intro x y hxy
    apply Multiplicative.toAdd.injective
    exact Matrix.GeneralLinearGroup.injective_upperRightHom hxy
  have heq := Nat.card_congr (MonoidHom.ofInjective hf_inj).toEquiv
  rw [← heq]
  -- |Multiplicative (ZMod p)| = |ZMod p| = p
  have : Nat.card (Multiplicative (ZMod p)) = Nat.card (ZMod p) :=
    Nat.card_congr (Multiplicative.toAdd)
  rw [this]
  classical
  rw [Nat.card_eq_fintype_card]
  exact ZMod.card p

/-- The cyclic subgroup `Subgroup.zpowers u` equals `U p`. -/
private lemma zpowers_u_eq_U (p : ℕ) [Fact p.Prime] : Subgroup.zpowers (u p) = U p := by
  haveI hp : p.Prime := Fact.out
  apply Subgroup.eq_of_le_of_card_ge
  · intro x hx
    rw [Subgroup.mem_zpowers_iff] at hx
    obtain ⟨n, rfl⟩ := hx
    rw [mem_U_iff]
    refine ⟨n • (1 : ZMod p), ?_⟩
    rw [u, AddChar.map_zsmul_eq_zpow]
  · rw [card_U]
    rw [Nat.card_zpowers, orderOf_u]

/-- The Borel subgroup: matrices with `m 1 0 = 0`, i.e. upper-triangular. -/
private def Borel (p : ℕ) [Fact p.Prime] : Subgroup (GL (Fin 2) (ZMod p)) where
  carrier := { g | (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 }
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    rw [ha, hb]; ring
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    -- inverse of upper triangular is upper triangular: use adjugate formula in 2x2.
    have h1 : (a⁻¹ : GL (Fin 2) (ZMod p)).val = (a.val)⁻¹ := by rw [Matrix.coe_units_inv]
    set a00 := (a : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0
    set a01 := (a : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1
    set a11 := (a : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1
    have eta : (a : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![a00, a01; 0, a11] := by
      have e := (a : Matrix (Fin 2) (Fin 2) (ZMod p)).eta_fin_two
      rw [e, ha]
    rw [h1, Matrix.inv_def]
    conv_lhs => rw [eta, Matrix.adjugate_fin_two_of]
    simp

private lemma mem_Borel_iff (p : ℕ) [Fact p.Prime] (g : GL (Fin 2) (ZMod p)) :
    g ∈ Borel p ↔ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := Iff.rfl

/-- Build a `GL` element from `(a, b, d)` with `a, d` units, as upper triangular `!![a,b;0,d]`. -/
private noncomputable def upperTriOfUnits (p : ℕ) [Fact p.Prime]
    (a : (ZMod p)ˣ) (b : ZMod p) (d : (ZMod p)ˣ) : GL (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mk'' !![(a : ZMod p), b; 0, (d : ZMod p)]
    (by
      have ha : (a : ZMod p) ≠ 0 := by
        intro h
        exact a.ne_zero h
      have hd : (d : ZMod p) ≠ 0 := by
        intro h
        exact d.ne_zero h
      rw [Matrix.det_fin_two_of]
      simpa using mul_ne_zero ha hd |>.isUnit)

private lemma upperTriOfUnits_val (p : ℕ) [Fact p.Prime]
    (a : (ZMod p)ˣ) (b : ZMod p) (d : (ZMod p)ˣ) :
    (upperTriOfUnits p a b d : Matrix (Fin 2) (Fin 2) (ZMod p))
      = !![(a : ZMod p), b; 0, (d : ZMod p)] := rfl

private lemma upperTriOfUnits_mem_Borel (p : ℕ) [Fact p.Prime]
    (a : (ZMod p)ˣ) (b : ZMod p) (d : (ZMod p)ˣ) :
    upperTriOfUnits p a b d ∈ Borel p := by
  show (upperTriOfUnits p a b d : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
  rw [upperTriOfUnits_val]; rfl

/-- For `g ∈ Borel p`, the `(0,0)` entry of `g` is a unit. -/
private lemma borel_apply_00_isUnit (p : ℕ) [Fact p.Prime] (g : Borel p) :
    IsUnit ((g : GL (Fin 2) (ZMod p)).val 0 0) := by
  have hg10 : (g : GL (Fin 2) (ZMod p)).val 1 0 = 0 := g.2
  have hdet : ((g : GL (Fin 2) (ZMod p)).val.det) =
      (g : GL (Fin 2) (ZMod p)).val 0 0 * (g : GL (Fin 2) (ZMod p)).val 1 1 := by
    rw [Matrix.det_fin_two, hg10]; ring
  have hdetU : IsUnit (g : GL (Fin 2) (ZMod p)).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.isUnit _
  rw [hdet] at hdetU
  exact (IsUnit.mul_iff.mp hdetU).1

private lemma borel_apply_11_isUnit (p : ℕ) [Fact p.Prime] (g : Borel p) :
    IsUnit ((g : GL (Fin 2) (ZMod p)).val 1 1) := by
  have hg10 : (g : GL (Fin 2) (ZMod p)).val 1 0 = 0 := g.2
  have hdet : ((g : GL (Fin 2) (ZMod p)).val.det) =
      (g : GL (Fin 2) (ZMod p)).val 0 0 * (g : GL (Fin 2) (ZMod p)).val 1 1 := by
    rw [Matrix.det_fin_two, hg10]; ring
  have hdetU : IsUnit (g : GL (Fin 2) (ZMod p)).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.isUnit _
  rw [hdet] at hdetU
  exact (IsUnit.mul_iff.mp hdetU).2

private noncomputable def borelEquiv (p : ℕ) [Fact p.Prime] :
    (ZMod p)ˣ × ZMod p × (ZMod p)ˣ ≃ Borel p where
  toFun := fun ⟨a, b, d⟩ => ⟨upperTriOfUnits p a b d, upperTriOfUnits_mem_Borel p a b d⟩
  invFun g :=
    ⟨(borel_apply_00_isUnit p g).unit, (g : GL (Fin 2) (ZMod p)).val 0 1,
     (borel_apply_11_isUnit p g).unit⟩
  left_inv := by
    rintro ⟨a, b, d⟩
    ext
    · show (upperTriOfUnits p a b d : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = (a : ZMod p)
      rw [upperTriOfUnits_val]; rfl
    · show (upperTriOfUnits p a b d : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = b
      rw [upperTriOfUnits_val]; rfl
    · show (upperTriOfUnits p a b d : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = (d : ZMod p)
      rw [upperTriOfUnits_val]; rfl
  right_inv := by
    intro g
    apply Subtype.ext
    apply Units.ext
    have hg10 : (g : GL (Fin 2) (ZMod p)).val 1 0 = 0 := g.2
    show (upperTriOfUnits p _ _ _ : Matrix (Fin 2) (Fin 2) (ZMod p))
      = (g : GL (Fin 2) (ZMod p)).val
    rw [upperTriOfUnits_val, IsUnit.unit_spec (borel_apply_00_isUnit p g),
        IsUnit.unit_spec (borel_apply_11_isUnit p g)]
    have eta := (g : GL (Fin 2) (ZMod p)).val.eta_fin_two
    conv_rhs => rw [eta]
    rw [hg10]

private lemma card_Borel (p : ℕ) [Fact p.Prime] :
    Nat.card (Borel p) = p * (p - 1) * (p - 1) := by
  haveI hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [← Nat.card_congr (borelEquiv p)]
  rw [Nat.card_prod, Nat.card_prod]
  have h1 : Nat.card ((ZMod p)ˣ) = p - 1 := by
    classical
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card_units p
  have h2 : Nat.card (ZMod p) = p := by
    classical
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [h1, h2]
  ring

end Sylow_GL2

/-- |GL_2(F_p)| = p * (p-1)² * (p+1). -/
private lemma card_GL_factored (p : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin 2) (ZMod p)) = p * ((p - 1) * (p - 1) * (p + 1)) := by
  haveI hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [Matrix.card_GL_field]
  simp only [Fin.prod_univ_two, pow_one]
  classical
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hcard]
  -- Goal now: (p^2 - p^0) * (p^2 - p^1) = p * ((p-1)*(p-1)*(p+1))
  -- (Fin coerce gives (i:ℕ) for i:Fin 2; should simplify pow)
  have h0 : (p : ℕ) ^ ((0 : Fin 2) : ℕ) = 1 := by simp
  have h1 : (p : ℕ) ^ ((1 : Fin 2) : ℕ) = p := by simp
  rw [h0, h1]
  have e1 : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have hpsq : 1 ≤ p ^ 2 := by nlinarith
    have h : ((p ^ 2 - 1 : ℕ) : ℤ) = (((p - 1) * (p + 1) : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub hpsq, Nat.cast_sub hp1]
      push_cast
      ring
    exact_mod_cast h
  have e2 : p ^ 2 - p = p * (p - 1) := by
    have h : ((p ^ 2 - p : ℕ) : ℤ) = ((p * (p - 1) : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub (by nlinarith), Nat.cast_sub hp1]
      push_cast
      ring
    exact_mod_cast h
  rw [e1, e2]
  ring

/-- Factorization at p of |GL_2(F_p)| equals 1. -/
private lemma factorization_card_GL (p : ℕ) [Fact p.Prime] :
    (Nat.card (GL (Fin 2) (ZMod p))).factorization p = 1 := by
  haveI hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [card_GL_factored]
  have hpos : 0 < (p - 1) * (p - 1) * (p + 1) := by
    have : 0 < p + 1 := by omega
    have hp1pos : 0 ≤ p - 1 := by omega
    rcases hp.eq_two_or_odd with h2 | hodd
    · subst h2; norm_num
    · have : 1 < p := hp.one_lt
      have : 0 < p - 1 := by omega
      positivity
  rw [Nat.factorization_mul hp.ne_zero hpos.ne']
  rw [Finsupp.coe_add, Pi.add_apply]
  rw [Nat.Prime.factorization_self hp]
  have hcoprime : ¬ p ∣ ((p - 1) * (p - 1) * (p + 1)) := by
    intro h
    have hp1lt : p - 1 < p := by omega
    rcases hp.dvd_mul.mp h with h1 | h2
    · rcases hp.dvd_mul.mp h1 with h11 | h12
      · -- p ∣ p - 1
        have hp1_pos : p - 1 > 0 := by
          rcases Nat.eq_zero_or_pos (p - 1) with hz | hpos
          · -- p = 1 contradicts prime
            have : p = 1 := by omega
            exact absurd this hp.ne_one
          · exact hpos
        have : p ≤ p - 1 := Nat.le_of_dvd hp1_pos h11
        omega
      · have hp1_pos : p - 1 > 0 := by
          rcases Nat.eq_zero_or_pos (p - 1) with hz | hpos
          · have : p = 1 := by omega
            exact absurd this hp.ne_one
          · exact hpos
        have : p ≤ p - 1 := Nat.le_of_dvd hp1_pos h12
        omega
    · -- p ∣ p+1
      have : p ∣ 1 := by
        have hd1 : p ∣ (p + 1 - p) := (Nat.dvd_sub h2 (dvd_refl p))
        simpa using hd1
      exact absurd (Nat.dvd_one.mp this) hp.ne_one
  rw [show ((p - 1) * (p - 1) * (p + 1)).factorization p = 0 from
    Nat.factorization_eq_zero_of_not_dvd hcoprime]

/-- U is a Sylow p-subgroup of GL_2(F_p). -/
private noncomputable def sylowU (p : ℕ) [Fact p.Prime] : Sylow p (GL (Fin 2) (ZMod p)) := by
  refine Sylow.ofCard (Sylow_GL2.U p) ?_
  rw [Sylow_GL2.card_U, factorization_card_GL]
  simp

/-- U is contained in the Borel. -/
private lemma U_le_Borel (p : ℕ) [Fact p.Prime] : Sylow_GL2.U p ≤ Sylow_GL2.Borel p := by
  intro x hx
  rw [Sylow_GL2.mem_U_iff] at hx
  obtain ⟨y, rfl⟩ := hx
  show (Matrix.GeneralLinearGroup.upperRightHom y : GL _ _).val 1 0 = 0
  simp

/-- For g ∈ Borel, conjugation maps `upperRightHom x` to `upperRightHom ((a*d⁻¹) * x)`. -/
private lemma Borel_conj_upperRight (p : ℕ) [Fact p.Prime] (g : GL (Fin 2) (ZMod p))
    (hg : g ∈ Sylow_GL2.Borel p) (x : ZMod p) :
    ∃ y : ZMod p, g * Matrix.GeneralLinearGroup.upperRightHom x * g⁻¹
      = Matrix.GeneralLinearGroup.upperRightHom y := by
  haveI hp : p.Prime := Fact.out
  set gb : Sylow_GL2.Borel p := ⟨g, hg⟩
  have hd := Sylow_GL2.borel_apply_11_isUnit p gb
  have hg10 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := hg
  -- Witness y = (g 0 0) * (g 1 1)⁻¹ * x.
  set d_inv : ZMod p := hd.unit.inv
  refine ⟨g.val 0 0 * d_inv * x, ?_⟩
  -- Show: g * u_x = u_y * g (and then multiply both sides on the right by g⁻¹).
  have key : g * Matrix.GeneralLinearGroup.upperRightHom x
      = Matrix.GeneralLinearGroup.upperRightHom (g.val 0 0 * d_inv * x) * g := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    set a := g.val 0 0
    set b := g.val 0 1
    set d := g.val 1 1
    have hgmat : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![a, b; 0, d] := by
      have eta := (g : Matrix (Fin 2) (Fin 2) (ZMod p)).eta_fin_two
      rw [eta, hg10]
    rw [hgmat]
    have hd_unit : d * d_inv = 1 := hd.unit.val_inv
    show (!![a, b; 0, d] * !![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p))
        = (!![1, a * d_inv * x; 0, 1] * !![a, b; 0, d] : Matrix (Fin 2) (Fin 2) (ZMod p))
    have hd_unit' : d_inv * d = 1 := by rw [mul_comm]; exact hd_unit
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    -- Both sides are now !![..,..;..,..]. We need entry-wise equality.
    have h_lhs_01 : a * x + b * 1 = 1 * b + a * d_inv * x * d := by
      have : a * d_inv * x * d = a * x := by
        have : a * d_inv * x * d = a * x * (d_inv * d) := by ring
        rw [this, hd_unit', mul_one]
      rw [this]; ring
    have h_lhs_00 : a * 1 + b * 0 = 1 * a + a * d_inv * x * 0 := by ring
    have h_lhs_10 : 0 * 1 + d * 0 = 0 * a + 1 * 0 := by ring
    have h_lhs_11 : 0 * x + d * 1 = 0 * b + 1 * d := by ring
    rw [show (!![a * 1 + b * 0, a * x + b * 1; 0 * 1 + d * 0, 0 * x + d * 1]
      : Matrix (Fin 2) (Fin 2) (ZMod p))
      = !![1 * a + a * d_inv * x * 0, 1 * b + a * d_inv * x * d;
           0 * a + 1 * 0, 0 * b + 1 * d] from by
      rw [h_lhs_00, h_lhs_01, h_lhs_10, h_lhs_11]]
  -- From key: g * u_x = u_y * g, so g * u_x * g⁻¹ = u_y * g * g⁻¹ = u_y.
  have : g * Matrix.GeneralLinearGroup.upperRightHom x * g⁻¹
      = Matrix.GeneralLinearGroup.upperRightHom (g.val 0 0 * d_inv * x) := by
    rw [key, mul_assoc, mul_inv_cancel, mul_one]
  exact this

/-- Borel is contained in normalizer of U. -/
private lemma Borel_le_normalizer (p : ℕ) [Fact p.Prime] :
    Sylow_GL2.Borel p ≤ (Sylow_GL2.U p).normalizer := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff'']
  intro h
  constructor
  · intro hh
    rw [Sylow_GL2.mem_U_iff] at hh
    obtain ⟨x, rfl⟩ := hh
    -- Need: g⁻¹ * (upperRightHom x) * g ∈ U
    -- Use Borel_conj_upperRight with g⁻¹ (g⁻¹ ∈ Borel since Borel is a subgroup).
    have hg_inv : g⁻¹ ∈ Sylow_GL2.Borel p := (Sylow_GL2.Borel p).inv_mem hg
    obtain ⟨y, hy⟩ := Borel_conj_upperRight p g⁻¹ hg_inv x
    rw [show g⁻¹ * Matrix.GeneralLinearGroup.upperRightHom x * g
      = g⁻¹ * Matrix.GeneralLinearGroup.upperRightHom x * g⁻¹⁻¹ from by
        rw [inv_inv]]
    rw [hy]
    rw [Sylow_GL2.mem_U_iff]
    exact ⟨y, rfl⟩
  · intro hh
    -- if g⁻¹*h*g ∈ U, then h = g * (g⁻¹*h*g) * g⁻¹.
    rw [Sylow_GL2.mem_U_iff] at hh
    obtain ⟨x, hx⟩ := hh
    have : h = g * Matrix.GeneralLinearGroup.upperRightHom x * g⁻¹ := by
      rw [hx]; group
    rw [this]
    obtain ⟨y, hy⟩ := Borel_conj_upperRight p g hg x
    rw [hy]
    rw [Sylow_GL2.mem_U_iff]
    exact ⟨y, rfl⟩

/-- For an arbitrary g, conjugation of `upperRightHom 1` gives a matrix whose `(1,0)` entry is `-c²/det`. -/
private lemma conj_upperRight_one_lower_left (p : ℕ) [Fact p.Prime] (g : GL (Fin 2) (ZMod p)) :
    (g * Matrix.GeneralLinearGroup.upperRightHom (1 : ZMod p) * g⁻¹ : GL (Fin 2) (ZMod p)).val 1 0
      = -((g.val 1 0) ^ 2) * (Ring.inverse (g.val.det)) := by
  set a := (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0
  set b := (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1
  set c := (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0
  set d := (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1
  have hgmat : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![a, b; c, d] :=
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)).eta_fin_two
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
  rw [Matrix.inv_def]
  show (g.val * (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p))
    * (Ring.inverse g.val.det • g.val.adjugate)) 1 0
    = -(c ^ 2) * Ring.inverse g.val.det
  rw [hgmat]
  rw [Matrix.adjugate_fin_two_of, Matrix.det_fin_two_of]
  rw [Matrix.mul_fin_two, Matrix.mul_smul, Matrix.mul_fin_two]
  simp only [Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty]
  -- After rw, the (1,0) entry is `Ring.inverse (a*d-b*c) * ((c*1 + d*0)*d + (c*1+d*1)*(-c))`
  show Ring.inverse (a * d - b * c) * ((c * 1 + d * 0) * d + (c * 1 + d * 1) * -c)
    = -(c ^ 2) * Ring.inverse (a * d - b * c)
  ring

/-- N(U) is contained in Borel. -/
private lemma normalizer_le_Borel (p : ℕ) [Fact p.Prime] :
    (Sylow_GL2.U p).normalizer ≤ Sylow_GL2.Borel p := by
  haveI hp : p.Prime := Fact.out
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  intro g hg
  rw [Subgroup.mem_normalizer_iff] at hg
  have hu1 : Matrix.GeneralLinearGroup.upperRightHom (1 : ZMod p) ∈ Sylow_GL2.U p := by
    rw [Sylow_GL2.mem_U_iff]; exact ⟨1, rfl⟩
  have hcg : g * Matrix.GeneralLinearGroup.upperRightHom (1 : ZMod p) * g⁻¹ ∈ Sylow_GL2.U p :=
    (hg _).mp hu1
  rw [Sylow_GL2.mem_U_iff] at hcg
  obtain ⟨y, hy⟩ := hcg
  have h_lower : (Matrix.GeneralLinearGroup.upperRightHom y : GL (Fin 2) (ZMod p)).val 1 0 = 0 := by
    show (!![1, y; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
    rfl
  have h_eq : (g * Matrix.GeneralLinearGroup.upperRightHom (1 : ZMod p) * g⁻¹ :
      GL (Fin 2) (ZMod p)).val 1 0 = 0 := by rw [← hy]; exact h_lower
  rw [conj_upperRight_one_lower_left] at h_eq
  -- -c² / det = 0, det invertible, so c² = 0, hence c = 0 (since ZMod p is a field).
  have hdet_unit : IsUnit (g.val.det) := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.isUnit _
  have hinv_ne_zero : Ring.inverse (g.val.det) ≠ 0 := by
    rw [Ring.inverse_eq_inv]
    -- Ring.inverse on a unit is the actual inverse, which is nonzero
    intro h
    obtain ⟨u, hu⟩ := hdet_unit
    have hu_inv : (u⁻¹ : (ZMod p)ˣ).val ≠ 0 := (u⁻¹).ne_zero
    rw [← hu] at h
    have : (↑u : ZMod p)⁻¹ = (↑u⁻¹ : ZMod p) := by
      rw [Units.val_inv_eq_inv_val]
    rw [this] at h
    exact hu_inv h
  show g.val 1 0 = 0
  set c := g.val 1 0
  have h_csq : c ^ 2 = 0 := by
    have h1 : -c ^ 2 = 0 := by
      rcases mul_eq_zero.mp h_eq with h | h
      · exact h
      · exact absurd h hinv_ne_zero
    linear_combination -h1
  -- ZMod p is a field; c² = 0 implies c = 0
  exact pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h_csq

/-- The normalizer of U equals the Borel. -/
private lemma normalizer_eq_Borel (p : ℕ) [Fact p.Prime] :
    (Sylow_GL2.U p).normalizer = Sylow_GL2.Borel p :=
  le_antisymm (normalizer_le_Borel p) (Borel_le_normalizer p)

/--
Prove that the number of Sylow $p$-subgroups of $\operatorname{GL}_2(\mathbb{F}_p)$ is $p + 1$.
-/
theorem card_sylow_gl_two_eq_add_one (p : ℕ) [Fact p.Prime] :
    Nat.card (Sylow p <| GL (Fin 2) (ZMod p)) = p + 1 := by
  haveI hp : p.Prime := Fact.out
  have hGL : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two, ZMod.card]
  -- Use sylowU and the characterization of #Sylow as index of normalizer.
  haveI : Finite (GL (Fin 2) (ZMod p)) := by
    haveI : Finite (ZMod p) := by haveI : NeZero p := ⟨hp.ne_zero⟩; exact Finite.of_fintype _
    infer_instance
  -- |Sylow p G| = [G : N(P)] for the Sylow p-subgroup P (= sylowU).
  have hcard_sylow := (sylowU p).card_eq_index_normalizer
  rw [hcard_sylow]
  -- N(P) where P = sylowU = U; so N(P) = N(U) = Borel.
  have hN : (sylowU p : Subgroup (GL (Fin 2) (ZMod p))).normalizer = Sylow_GL2.Borel p := by
    show (Sylow_GL2.U p).normalizer = Sylow_GL2.Borel p
    exact normalizer_eq_Borel p
  rw [hN]
  -- index = |G| / |Borel|
  have hidx : (Sylow_GL2.Borel p).index = p + 1 := by
    have h1 : (Sylow_GL2.Borel p).index * Nat.card (Sylow_GL2.Borel p)
        = Nat.card (GL (Fin 2) (ZMod p)) := Subgroup.index_mul_card _
    rw [Sylow_GL2.card_Borel, card_GL_factored] at h1
    have hp1pos : 0 < p - 1 := by
      have := hp.one_lt
      omega
    have hppos : 0 < p := hp.pos
    have hkey : (Sylow_GL2.Borel p).index * (p * (p - 1) * (p - 1))
        = p * ((p - 1) * (p - 1) * (p + 1)) := h1
    have : (Sylow_GL2.Borel p).index = p + 1 := by
      have hpos_factor : 0 < p * (p - 1) * (p - 1) := by
        have hp1 : 0 < p - 1 := by have := hp.one_lt; omega
        positivity
      have h2 : (p + 1) * (p * (p - 1) * (p - 1))
          = p * ((p - 1) * (p - 1) * (p + 1)) := by ring
      rw [← h2] at hkey
      exact Nat.eq_of_mul_eq_mul_right hpos_factor hkey
    exact this
  exact hidx
