module

import HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter2.OrdinaryCoherentBase

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial

namespace PrintedOppositeYonedaRestrictionExamples

noncomputable section

private abbrev Point := (SimplicialObject.const Type).obj PUnit
private abbrev Two := (SimplicialObject.const Type).obj Bool
private abbrev S := nerve (Fin 2)

private def values : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (SSet.const true : Point ⟶ Two)

private theorem kanValues (i : Fin 2) : (values.obj i).KanComplex := by
  fin_cases i
  · exact kanComplex_const PUnit
  · exact kanComplex_const Bool

private abbrev original := strictKanDiagramNerve values kanValues

private abbrev doubleOppositeIndex :=
  (SSet.uliftFunctor.{1,0}).map (SSet.opFunctorCompOpFunctorIso.app S).hom

private abbrev originalPresheaf := doubleOppositeIndex ≫ original

-- Restrict the actual nonconstant family along its double-opposite index isomorphism.
example : IsIso (LeanFormalizations.Quasicategories.joinExtensionsRestrict doubleOppositeIndex
    original) :=
  isIso_joinExtensionsRestrict_of_shapeIso
    ((SSet.uliftFunctor.{1,0}).mapIso (SSet.opFunctorCompOpFunctorIso.app S)) original

private abbrev step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

-- The comparison uses the original nonconstant diagram over the whole walking arrow.
example :
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection
        (printedRepresentedDiagramOnOppositePresheaves S original)))
      (Over.mk (pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{2,1}).map original ≫ spacesValueUniverseLift))) :=
  printedRepresentedDiagramOnOppositePresheaves_zigzag S original

-- The original nondegenerate edge evaluates to the prescribed enriched map.
example :
    ((originalPresheaf.app (op ⦋1⦌)
        ((SSet.uliftFunctor.{1,0}).map (SSet.opFunctorCompOpFunctorIso.app S).inv
          |>.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ step)))).map
      (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1))) =
        CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{0}
          ((strictKanDiagram values kanValues).map step) := by
  exact strictKanDiagramNerve_edge values kanValues step


-- The nondegenerate edge selects true, one of the two different target vertices.
example :
    (values.map step).app (op ⦋0⦌) PUnit.unit = true ∧
      (values.map step).app (op ⦋0⦌) PUnit.unit ≠ false :=
  ⟨rfl, Bool.noConfusion⟩

end

end PrintedOppositeYonedaRestrictionExamples
