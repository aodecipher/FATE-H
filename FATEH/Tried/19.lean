import Mathlib

/--
Prove that any finite group is isomorphic to a subgroup of $A_n$ for some $n$.
-/
theorem exists_subgroup_alternatingGroup_mulEquiv {G : Type} [Group G] [Finite G] :
    ∃ (n : ℕ) (H : Subgroup (alternatingGroup (Fin n))), Nonempty (G ≃* H) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  -- Doubled left-multiplication action of G on G ⊕ G:
  -- g · (Sum.inl h) = Sum.inl (g*h), g · (Sum.inr h) = Sum.inr (g*h).
  -- Each induced permutation has sign 1, hence lies in the alternating group.
  let φ : G →* Equiv.Perm (G ⊕ G) :=
    (Equiv.Perm.sumCongrHom G G).comp
      (((MonoidHom.id (Equiv.Perm G)).prod (MonoidHom.id (Equiv.Perm G))).comp
        (MulAction.toPermHom G G))
  have hφ_alt : ∀ g, φ g ∈ alternatingGroup (G ⊕ G) := by
    intro g
    rw [Equiv.Perm.mem_alternatingGroup]
    show Equiv.Perm.sign ((Equiv.Perm.sumCongrHom G G)
        (MulAction.toPermHom G G g, MulAction.toPermHom G G g)) = 1
    rw [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sign_sumCongr]
    exact Int.units_mul_self _
  let ψ : G →* (alternatingGroup (G ⊕ G)) := φ.codRestrict _ hφ_alt
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have hφab : φ a = φ b := Subtype.ext_iff.mp hab
    have happ : (φ a) (Sum.inl (1 : G)) = (φ b) (Sum.inl 1) := by rw [hφab]
    have ha : (φ a) (Sum.inl (1 : G)) = Sum.inl a := by
      show ((Equiv.Perm.sumCongrHom G G)
        (MulAction.toPermHom G G a, MulAction.toPermHom G G a))
          (Sum.inl 1) = Sum.inl a
      rw [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
          MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul, mul_one]
    have hb : (φ b) (Sum.inl (1 : G)) = Sum.inl b := by
      show ((Equiv.Perm.sumCongrHom G G)
        (MulAction.toPermHom G G b, MulAction.toPermHom G G b))
          (Sum.inl 1) = Sum.inl b
      rw [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
          MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul, mul_one]
    rw [ha, hb] at happ
    exact Sum.inl.inj happ
  let m := Fintype.card (G ⊕ G)
  let e : G ⊕ G ≃ Fin m := Fintype.equivFin _
  let alt_iso : alternatingGroup (G ⊕ G) ≃* alternatingGroup (Fin m) := e.altCongrHom
  let final : G →* alternatingGroup (Fin m) := alt_iso.toMonoidHom.comp ψ
  have hfinal_inj : Function.Injective final :=
    alt_iso.injective.comp hψ_inj
  exact ⟨m, final.range, ⟨MonoidHom.ofInjective hfinal_inj⟩⟩
