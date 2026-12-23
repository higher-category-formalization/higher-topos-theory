module

public import HigherToposTheory.Chapter5.IndUniversalProperty
import all Examples.CompactYonedaInInd
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Restriction of a nonconstant continuous Ind-functor

Evaluate at the target vertex of the walking arrow. The restricted functor
takes that arrow from an empty space to an inhabited space.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.IndUniversalProperty

noncomputable section

open CompactYonedaInInd
open HigherToposTheory.IndUniversalProperty

private local instance : ArrowShape.Quasicategory :=
  (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{0, 1}
    Cardinal.isRegular_aleph0).quasicategory

private abbrev B := (indObjects ArrowShape κ : SSet.{1})
private abbrev L := continuousFunctors ArrowShape κ spaces.{0}

private def continuousEvaluation : (L : SSet.{1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv B spaces.{0} evaluation,
    (mem_continuousFunctors_obj_zero _ _ _ _).2 (by
      rw [Equiv.symm_apply_apply]
      exact fun hK c hc ↦ isColimitDiagram_printedIndEvaluation hK c hc (endpoint 1))⟩

private def restrictedEvaluation : I ⟶ spaces.{0} :=
  (uliftStdIso.{0, 1} ⦋1⦌).inv ≫
    (functionSpaceVertexEquiv ((SSet.uliftFunctor.{1, 0}).obj ArrowShape) spaces.{0}).symm
      ((yonedaRestriction ArrowShape Cardinal.isRegular_aleph0 spaces.{0}).app (op ⦋0⦌)
        continuousEvaluation)

/-- The actual restriction sends the original walking arrow to the evaluation
of its literal Yoneda image, and this diagram has distinct endpoint values. -/
private theorem restriction_walkingArrow :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{1, 1, 0} spaces.{0} κ ∧
      restrictedEvaluation = diagram ≫ evaluation ∧
      IsEmpty ((spaces.vertexEquiv (restrictedEvaluation.app (op ⦋0⦌) (largeEndpoint 0))).obj _⦋0⦌) ∧
      Nonempty ((spaces.vertexEquiv (restrictedEvaluation.app (op ⦋0⦌) (largeEndpoint 1))).obj _⦋0⦌) := by
  have he : restrictedEvaluation = diagram ≫ evaluation := by
    unfold restrictedEvaluation
    rw [yonedaRestriction_eq, NatTrans.comp_app_apply]
    change (uliftStdIso.{0, 1} ⦋1⦌).inv ≫
      (functionSpaceVertexEquiv _ _).symm
        (((pre (printedIndYoneda ArrowShape Cardinal.isRegular_aleph0)).app spaces.{0}).app (op ⦋0⦌)
          (functionSpaceVertexEquiv B spaces.{0} evaluation)) = _
    rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, ← Category.assoc]
    rfl
  rw [he]
  refine ⟨?_, rfl, compactYonedaWalkingArrow.2.1, compactYonedaWalkingArrow.2.2.1⟩
  intro K _ _ d
  exact exists_colimitDiagram_spaces d

/-- The evaluation diagram on the full essential image extends strictly to
a continuous functor on the original Ind-category of the walking arrow. -/
private theorem evaluation_has_strict_extension :
    let R := representables ArrowShape Cardinal.isRegular_aleph0
    ∃ f : B ⟶ spaces.{0}, R.ι ≫ f = R.ι ≫ evaluation ∧ PreservesSmallKappaFilteredColimits.{1, 1, 0} f κ := by
  dsimp only
  obtain ⟨f, h, hf⟩ := exists_isPointwiseLeftKan Cardinal.isRegular_aleph0 restriction_walkingArrow.1
    ((representables ArrowShape Cardinal.isRegular_aleph0).ι ≫ evaluation)
  exact ⟨f, h, preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan _ hf⟩

end
end HigherToposTheory.Examples.IndUniversalProperty
