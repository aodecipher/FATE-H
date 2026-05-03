import Mathlib

open Function

namespace CardAddAut108

private abbrev M : Type := ZMod 3 × ZMod 9

private lemma three_smul_zmod3 (a : ZMod 3) : (3 : ℕ) • a = 0 := by
  rw [nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 from by decide, zero_mul]

private lemma nine_smul_zmod9 (b : ZMod 9) : (9 : ℕ) • b = 0 := by
  rw [nsmul_eq_mul, show ((9 : ℕ) : ZMod 9) = 0 from by decide, zero_mul]

private lemma nine_smul_zmod3 (a : ZMod 3) : (9 : ℕ) • a = 0 := by
  rw [nsmul_eq_mul, show ((9 : ℕ) : ZMod 3) = 0 from by decide, zero_mul]

private lemma nine_smul_M (q : M) : (9 : ℕ) • q = 0 :=
  Prod.ext (nine_smul_zmod3 q.1) (nine_smul_zmod9 q.2)

/-- Build `ZMod n →+ A` from `a : A` with `(n : ℕ) • a = 0`. -/
private def liftHom (n : ℕ) {A : Type*} [AddGroup A] (a : A) (h : (n : ℕ) • a = 0) :
    ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A a, by
    show ((n : ℤ) • a) = 0
    rw [natCast_zsmul]; exact h⟩

private lemma liftHom_natCast (n : ℕ) {A : Type*} [AddGroup A] (a : A)
    (h : (n : ℕ) • a = 0) (k : ℕ) :
    liftHom n a h ((k : ZMod n)) = k • a := by
  unfold liftHom
  rw [show ((k : ℕ) : ZMod n) = ((k : ℤ) : ZMod n) from by push_cast; rfl]
  rw [ZMod.lift_coe]
  show (k : ℤ) • a = k • a
  rw [natCast_zsmul]

private lemma liftHom_apply3 (a : ZMod 3) (p : M) (h : (3 : ℕ) • p = 0) :
    liftHom 3 p h a = a.val • p := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact liftHom_natCast 3 p h a.val

private lemma liftHom_apply9 (b : ZMod 9) (q : M) (h : (9 : ℕ) • q = 0) :
    liftHom 9 q h b = b.val • q := by
  conv_lhs => rw [← ZMod.natCast_zmod_val b]
  exact liftHom_natCast 9 q h b.val

/-- The function from a pair `(p, q)`. -/
private def fp (p q : M) (ab : M) : M := ab.1.val • p + ab.2.val • q

/-- The hom from a pair `(p, q)` with `3 • p = 0`. -/
private def homFromPair (p : M) (hp : (3 : ℕ) • p = 0) (q : M) : M →+ M :=
  AddMonoidHom.coprod (liftHom 3 p hp) (liftHom 9 q (nine_smul_M q))

private lemma homFromPair_apply (p : M) (hp : (3 : ℕ) • p = 0) (q : M) (ab : M) :
    homFromPair p hp q ab = ab.1.val • p + ab.2.val • q := by
  obtain ⟨a, b⟩ := ab
  show AddMonoidHom.coprod (liftHom 3 p hp) (liftHom 9 q (nine_smul_M q)) (a, b)
       = a.val • p + b.val • q
  rw [AddMonoidHom.coprod_apply, liftHom_apply3, liftHom_apply9]

private lemma homFromPair_eq_fp (p : M) (hp : (3 : ℕ) • p = 0) (q : M) :
    (homFromPair p hp q : M → M) = fp p q := by
  funext ab
  rw [homFromPair_apply]; rfl

private lemma val_one_zmod3 : (1 : ZMod 3).val = 1 := rfl
private lemma val_zero_zmod9 : (0 : ZMod 9).val = 0 := rfl
private lemma val_zero_zmod3 : (0 : ZMod 3).val = 0 := rfl
private lemma val_one_zmod9 : (1 : ZMod 9).val = 1 := rfl

private lemma homFromPair_apply_e1 (p : M) (hp : (3 : ℕ) • p = 0) (q : M) :
    homFromPair p hp q (1, 0) = p := by
  rw [homFromPair_apply]
  show (1 : ZMod 3).val • p + (0 : ZMod 9).val • q = p
  rw [val_one_zmod3, val_zero_zmod9, one_smul, zero_smul, add_zero]

private lemma homFromPair_apply_e2 (p : M) (hp : (3 : ℕ) • p = 0) (q : M) :
    homFromPair p hp q (0, 1) = q := by
  rw [homFromPair_apply]
  show (0 : ZMod 3).val • p + (1 : ZMod 9).val • q = q
  rw [val_zero_zmod3, val_one_zmod9, zero_smul, one_smul, zero_add]

private lemma three_smul_image_e1 (φ : M →+ M) : (3 : ℕ) • φ (1, 0) = 0 := by
  rw [← AddMonoidHom.map_nsmul]
  have : (3 : ℕ) • ((1, 0) : M) = 0 := by
    refine Prod.ext ?_ ?_
    · exact three_smul_zmod3 1
    · show (3 : ℕ) • (0 : ZMod 9) = 0
      rw [smul_zero]
  rw [this, map_zero]

private lemma val_smul_e1_e2 (a : ZMod 3) (b : ZMod 9) :
    a.val • ((1, 0) : M) + b.val • ((0, 1) : M) = (a, b) := by
  refine Prod.ext ?_ ?_
  · show a.val • (1 : ZMod 3) + b.val • (0 : ZMod 3) = a
    rw [smul_zero, add_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  · show a.val • (0 : ZMod 9) + b.val • (1 : ZMod 9) = b
    rw [smul_zero, zero_add, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private lemma aut_eq_homFromPair (φ : AddAut M) (ab : M) :
    φ ab = homFromPair (φ (1, 0)) (three_smul_image_e1 (φ : M →+ M)) (φ (0, 1)) ab := by
  obtain ⟨a, b⟩ := ab
  rw [homFromPair_apply]
  show φ (a, b) = a.val • φ (1, 0) + b.val • φ (0, 1)
  rw [← val_smul_e1_e2 a b]
  show (φ : M →+ M) (a.val • ((1, 0) : M) + b.val • ((0, 1) : M))
       = a.val • φ (1, 0) + b.val • φ (0, 1)
  rw [map_add, AddMonoidHom.map_nsmul, AddMonoidHom.map_nsmul]
  rfl

/-- The subtype of pairs that produce automorphisms. -/
private def goodPairs : Type :=
  { pq : M × M //
    (3 : ℕ) • pq.1 = 0 ∧ Function.Bijective (fp pq.1 pq.2) }

private instance : Fintype goodPairs := by
  unfold goodPairs
  infer_instance

private lemma card_goodPairs : Fintype.card goodPairs = 108 := by
  show Fintype.card { pq : M × M //
    (3 : ℕ) • pq.1 = 0 ∧ Function.Bijective (fp pq.1 pq.2) } = 108
  unfold fp M
  native_decide

/-- The forward map: automorphism to its pair of generator-images. -/
private def autToPair (φ : AddAut M) : goodPairs :=
  ⟨(φ (1, 0), φ (0, 1)),
    three_smul_image_e1 (φ : M →+ M),
    by
      have hfunc : (φ : M → M) = fp (φ (1, 0)) (φ (0, 1)) := by
        funext ab
        rw [aut_eq_homFromPair φ ab]
        show (homFromPair (φ (1, 0)) _ (φ (0, 1)) : M →+ M) ab
             = fp (φ (1, 0)) (φ (0, 1)) ab
        rw [show ((homFromPair (φ (1, 0)) (three_smul_image_e1 (φ : M →+ M)) (φ (0, 1))
                  : M →+ M) : M → M) = fp (φ (1, 0)) (φ (0, 1)) from
            homFromPair_eq_fp _ _ _]
      rw [← hfunc]
      exact φ.bijective⟩

/-- The backward map: pair to automorphism. -/
private noncomputable def pairToAut (pq : goodPairs) : AddAut M :=
  AddEquiv.ofBijective (homFromPair pq.val.1 pq.property.1 pq.val.2)
    (by
      rw [show ((homFromPair pq.val.1 pq.property.1 pq.val.2 : M →+ M) : M → M)
          = fp pq.val.1 pq.val.2 from homFromPair_eq_fp _ _ _]
      exact pq.property.2)

private lemma pairToAut_apply (pq : goodPairs) (ab : M) :
    pairToAut pq ab = homFromPair pq.val.1 pq.property.1 pq.val.2 ab := by
  unfold pairToAut
  rw [AddEquiv.ofBijective_apply]

private lemma autToPair_pairToAut (pq : goodPairs) : autToPair (pairToAut pq) = pq := by
  apply Subtype.ext
  show (pairToAut pq (1, 0), pairToAut pq (0, 1)) = pq.val
  obtain ⟨⟨p, q⟩, hp, _hbij⟩ := pq
  refine Prod.ext ?_ ?_
  · show pairToAut ⟨(p, q), hp, _hbij⟩ (1, 0) = p
    rw [pairToAut_apply]
    exact homFromPair_apply_e1 p hp q
  · show pairToAut ⟨(p, q), hp, _hbij⟩ (0, 1) = q
    rw [pairToAut_apply]
    exact homFromPair_apply_e2 p hp q

private lemma pairToAut_autToPair (φ : AddAut M) : pairToAut (autToPair φ) = φ := by
  apply AddEquiv.ext
  intro ab
  rw [pairToAut_apply]
  show homFromPair (autToPair φ).val.1 (autToPair φ).property.1 (autToPair φ).val.2 ab = φ ab
  show homFromPair (φ (1, 0)) (three_smul_image_e1 (φ : M →+ M)) (φ (0, 1)) ab = φ ab
  rw [← aut_eq_homFromPair]

/-- The bijection between `AddAut M` and the subtype `goodPairs`. -/
private noncomputable def autEquivPairs : AddAut M ≃ goodPairs where
  toFun := autToPair
  invFun := pairToAut
  left_inv := pairToAut_autToPair
  right_inv := autToPair_pairToAut

end CardAddAut108

/--
Prove that the order of Aut(Z_3 × Z_9) is 108.
-/
theorem card_addAut_eq_108 : Nat.card (AddAut <| ZMod 3 × ZMod 9) = 108 := by
  classical
  rw [Nat.card_congr CardAddAut108.autEquivPairs, Nat.card_eq_fintype_card,
      CardAddAut108.card_goodPairs]
