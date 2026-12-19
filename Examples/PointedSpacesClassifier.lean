module

import HigherToposTheory.Chapter3.PointedSpacesClassifier

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

namespace PointedSpacesClassifierExamples

noncomputable section

private abbrev Point := (SimplicialObject.const Type).obj PUnit
private abbrev Two := (SimplicialObject.const Type).obj Bool

private def family : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (SSet.const true : Point ⟶ Two)

private theorem family_kan (i : Fin 2) : (family.obj i).KanComplex := by
  fin_cases i
  · exact kanComplex_const PUnit
  · exact kanComplex_const Bool

-- A point maps to one of the two distinct vertices in the next space.
example : (family.map (homOfLE (show (0 : Fin 2) ≤ 1 from by decide))).app (op ⦋0⦌) PUnit.unit = true :=
  rfl

example :
    strictKanDiagramPointedLeftComparison family family_kan ≫
      pullback.snd pointedSpacesProjection (strictKanDiagramNerve family family_kan) =
      opFunctor.map ((SSet.uliftFunctor.{1, 0}).map
        (ordinaryOppositeUnstraightening (family ⋙ opFunctor)).hom) ≫
        (opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)))).hom :=
  strictKanDiagramPointedLeftComparison_projection family family_kan

example : leftFibrations pointedSpacesProjection.{0} :=
  leftFibrations_pointedSpacesProjection

open SimplicialPresheaf.Correspondence (old apex)

-- At the two-point stage the mixed map is the double-opposite identification
-- followed by the internal Hom isomorphism out of the point.
example :
    (strictKanDiagramPointedCorrespondence family family_kan).map
        (old (ordinaryOppositePresheaf (family ⋙ opFunctor)) (op 1))
        (apex (ordinaryOppositePresheaf (family ⋙ opFunctor))) =
      (opFunctorCompOpFunctorIso.app Two).hom ≫ (MonoidalClosed.unitNatIso.app Two).hom :=
  strictKanDiagramPointedCorrespondence_mixed family family_kan 1

end

end PointedSpacesClassifierExamples
