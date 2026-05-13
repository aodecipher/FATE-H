import Mathlib

/--
If $F$ is a field that is not perfect, show that $F$ has a nontrivial purely inseparable
extension.
-/
theorem exists_isPurelyInseparable_and_bot_lt {F : Type} [Field F] (h : ¬ PerfectField F) :
    ∃ E : IntermediateField F (AlgebraicClosure F), IsPurelyInseparable F E ∧ ⊥ < E := by
  haveI : PerfectField (AlgebraicClosure F) := IsAlgClosed.perfectField _
  refine ⟨perfectClosure F (AlgebraicClosure F), inferInstance, ?_⟩
  rw [bot_lt_iff_ne_bot]
  intro heq
  exact h (perfectField_of_perfectClosure_eq_bot F (AlgebraicClosure F) heq)
