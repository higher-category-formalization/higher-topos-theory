module

import HigherToposTheory.Chapter3.PointedSpacesComparisonIso
import all Examples.PointedSpacesClassifier

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open PointedSpacesClassifierExamples

namespace PointedSpacesComparisonIsoExamples

noncomputable section

example : IsIso (strictKanDiagramPointedComparison family family_kan) :=
  isIso_strictKanDiagramPointedComparison family family_kan

example : IsIso (strictKanDiagramPointedLeftComparison family family_kan) :=
  isIso_strictKanDiagramPointedLeftComparison family family_kan

-- The isomorphism lies over the original spaces-valued diagram, including
-- the arrow from the point to the selected vertex of the two-point stage.
example :
    strictKanDiagramPointedLeftComparison family family_kan ≫
      pullback.snd pointedSpacesProjection (strictKanDiagramNerve family family_kan) =
      opFunctor.map ((SSet.uliftFunctor.{1, 0}).map
        (ordinaryOppositeUnstraightening (family ⋙ opFunctor)).hom) ≫
        (opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)))).hom :=
  strictKanDiagramPointedLeftComparison_projection family family_kan

end

end PointedSpacesComparisonIsoExamples
