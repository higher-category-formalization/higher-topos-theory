module

public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F : MarkedSimplicialPresheafDiagram D) (x : D) (n : ℕ)

local instance (C : SmallSimplicialCategory.{u}) :
    HasColimitsOfShape (Discrete (Fin (n + 1) → B)) (MarkedSimplicialPresheafDiagram C) :=
  hasColimitsOfShape_of_markedValues

/-- The coefficient of an extended bar degree has its initial sharp Hom
in the full label and its horizontal chain in the smaller label. -/
def markedExtendedBarCoefficient (b : Fin (n + 1) → B) : MarkedSSet.{u} :=
  sharp.obj (x ⟶[SSet.{u}] i.obj (b 0)) ⊗ markedBarChain ((restrict i).obj F) n b

private abbrev extendedFreeDiagram (b : Fin (n + 1) → B) :=
  (freeMarkedEvaluation (b 0)).obj (markedBarChain ((restrict i).obj F) n b)

private def markedExtendedBarCoefficientIso (b : Fin (n + 1) → B) :
    (extend i ⋙ evaluate x).obj (extendedFreeDiagram i F n b) ≅ markedExtendedBarCoefficient i F x n b := by
  let Q := markedBarChain ((restrict i).obj F) n b
  exact ((evaluate x).mapIso ((extendFreeMarkedEvaluationIso i (b 0)).app Q)).trans
    (freeMarkedEvaluationValueIso (i.obj (b 0)) x Q)

/-- Evaluate the literal marked left extension of an actual bar degree
as the coproduct of its original chain coefficients with unrestricted
initial connectors. -/
def markedExtendedBarDegreeValueIso :
    (extend i ⋙ evaluate x).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌)) ≅
      ∐ markedExtendedBarCoefficient i F x n := by
  let E := extend i ⋙ evaluate x
  let : E.IsLeftAdjoint := ((extendAdjunction i).comp (cofreeMarkedEvaluationAdjunction x)).isLeftAdjoint
  let e := E.mapIso (markedBarHorizontalFreeIso ((restrict i).obj F) n).symm
  exact e.trans ((PreservesCoproduct.iso E (extendedFreeDiagram i F n)).trans
    (Sigma.mapIso (markedExtendedBarCoefficientIso i F x n)))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
