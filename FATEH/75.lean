import Mathlib

/--
Suppose \( A \) and \( B \) are commutative rings containing a field \( k \), with \( B \)
finitely generated over \( k \) as a ring. If \( \varphi : A \to B \) is a ring homomorphism with
\( \varphi|_k = \text{Id} \) and if \( Q \subset B \) is a maximal ideal, prove that \( \varphi^{-1}
(Q) \subset A \) is a maximal ideal.
-/
theorem comap_isMaximal_of_finiteType {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k B] (φ : A →ₐ[k] B) (Q : Ideal B) [hQ : Q.IsMaximal] :
    (Ideal.comap φ Q).IsMaximal := by
  haveI : Q.IsPrime := hQ.isPrime
  haveI : (Ideal.comap φ Q).IsPrime := inferInstance
  haveI : IsDomain (A ⧸ Ideal.comap φ Q) := inferInstance
  haveI hIntBQ : Algebra.IsIntegral k (B ⧸ Q) := by
    letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
    haveI : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
    exact inferInstance
  haveI : Algebra.IsIntegral k (A ⧸ Ideal.comap φ Q) :=
    Algebra.IsIntegral.of_injective (Ideal.quotientMapₐ Q φ le_rfl) Ideal.quotientMap_injective
  exact Ideal.Quotient.maximal_of_isField _ (isField_of_isIntegral_of_isField' (Field.toIsField k))
