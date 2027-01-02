import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import Examples.InfinityColimits

/-! A coproduct of two distinct propositions gives a limit in the opposite of the
simplicial nerve of `Prop`. A cocone that fails the coproduct property gives a cone
that fails the limit property. -/

open CategoryTheory HigherToposTheory InfinityColimitsTests SSet
open scoped Simplicial

namespace OppositeColimitDiagramsExamples

private noncomputable abbrev disjunctionDiagram :=
  (simplicialUndercategoryVertexEquiv (pairDiagram False True)
    (disjunctionCocone False True)).val

example : IsLimitDiagram (oppositeCoconeDiagram disjunctionDiagram) :=
  (isColimitDiagram_iff_isLimitDiagram_opposite _).1
    ((isInfinityColimit_iff_isColimitDiagram _ _).1 (isInfinityColimit_disjunctionCocone False True))

example :
    simplicialJoinInr Δ[0] Two.op ≫ oppositeCoconeDiagram disjunctionDiagram =
      opFunctor.map (pairDiagram False True) := by
  rw [oppositeCoconeDiagram_restrict]
  exact congrArg opFunctor.map
    (simplicialUndercategoryVertexEquiv (pairDiagram False True)
      (disjunctionCocone False True)).property

example :
    (simplicialUndercategoryOpIso (pairDiagram False True)).hom ≫
      simplicialOvercategoryProjection (opFunctor.map (pairDiagram False True)) =
        opFunctor.map (simplicialUndercategoryProjection (pairDiagram False True)) :=
  simplicialUndercategoryOpIso_hom_projection _

private noncomputable abbrev falseCoconeWithTrueApex :=
  (simplicialUndercategoryVertexEquiv (pairDiagram False False)
    (coconeAt (pairDiagram False False) True fun _ _ ↦ trivial)).val

example : ¬ IsLimitDiagram (oppositeCoconeDiagram falseCoconeWithTrueApex) := by
  intro h
  exact not_isInfinityColimit_true
    ((isInfinityColimit_iff_isColimitDiagram _ _).2 ((isColimitDiagram_iff_isLimitDiagram_opposite _).2 h))

end OppositeColimitDiagramsExamples
