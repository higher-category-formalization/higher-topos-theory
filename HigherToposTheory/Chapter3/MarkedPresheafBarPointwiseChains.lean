module

public import HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B) (n : ℕ)

local instance :
    HasColimitsOfShape (Discrete (Fin (n + 1) → B)) (MarkedSimplicialPresheafDiagram B) :=
  hasColimitsOfShape_of_markedValues

/-- The chain term in the evaluated bar has the initial original enriched
arrow out of the evaluation object, followed by the original bar chain. -/
def markedEvaluatedBarChain (b : Fin (n + 1) → B) : MarkedSSet.{u} :=
  MarkedSSet.sharp.obj (x ⟶[SSet.{u}] b 0) ⊗ markedBarChain F n b

/-- The actual evaluation of the free marked bar degree is the coproduct of
its marked evaluated chains. -/
def markedBarDegreeValueIso :
    (markedBarDegree F n).value x ≅ ∐ markedEvaluatedBarChain F x n := by
  let E := evaluate x
  let : E.IsLeftAdjoint := (cofreeMarkedEvaluationAdjunction x).isLeftAdjoint
  let D (b : Fin (n + 1) → B) := (freeMarkedEvaluation (b 0)).obj (markedBarChain F n b)
  exact (PreservesCoproduct.iso E D).trans
    (Sigma.mapIso fun b ↦ freeMarkedEvaluationValueIso (b 0) x (markedBarChain F n b))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
