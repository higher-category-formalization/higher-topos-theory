module

import HigherToposTheory.Chapter6.SheafUniversalProperty
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import all Examples.ProductFiniteLimits

/-!
# Examples for HTT Proposition 6.2.3.20

The small ∞-category is `C = Δ[1]`, which has finite limits, and the target is the
presheaf ∞-category `X = P(Δ[1])`, which satisfies the Giraud axioms. The Yoneda
embedding `Δ[1] → P(Δ[1])` is a nonconstant left exact functor, so it lies in the
essential image of `J`.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial
open HigherToposTheory HigherToposTheory.PresheafAmbient
open HigherToposTheory.Examples.ProductFiniteLimits (admitsFiniteColimits_op_deltaOne)

namespace SheafUniversalPropertyExamples

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev X : SSet.{1} := PresheafAmbient.presheaves.{0, 0} A

/-- `J : Fun^*(P(Δ[1]), X) → Fun(Δ[1], X)` is fully faithful. -/
example : SimplicialMap.IsFullyFaithful (leftExactYonedaRestriction.{0, 0} A X) :=
  isFullyFaithful_leftExactYonedaRestriction A (presheaves_admitsSmallColimits A)

/-- The Yoneda embedding of `Δ[1]` is left exact. -/
example : IsLeftExact (PresheafAmbient.yoneda.{0, 0} A) :=
  isLeftExact_yoneda admitsFiniteColimits_op_deltaOne

/-- The Yoneda embedding of `Δ[1]` lies in the essential image of `J`. -/
example : (mapHomotopyCategory (leftExactYonedaRestriction.{0, 0} A X)).essImage
    (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{0, 0} A))) :=
  (mem_essImage_leftExactYonedaRestriction_iff admitsFiniteColimits_op_deltaOne
    (presheaves_admitsSmallColimits A) (presheaves_hasSmallUniversalColimits A)
    (hasDisjointCoproducts A) (isEffectiveGroupoid A) _).2
      (isLeftExact_yoneda admitsFiniteColimits_op_deltaOne)

/-- `Fun^*(P(Δ[1]), X) ≃ Fun^{lex}(Δ[1], X)`. -/
example : SimplicialMap.IsCategoricalEquivalence
    (leftExactYonedaCorestriction.{0, 0} admitsFiniteColimits_op_deltaOne X) :=
  isCategoricalEquivalence_leftExactYonedaCorestriction admitsFiniteColimits_op_deltaOne
    (presheaves_admitsSmallColimits A)
    (presheaves_hasSmallUniversalColimits A) (hasDisjointCoproducts A) (isEffectiveGroupoid A)

end

end SheafUniversalPropertyExamples
