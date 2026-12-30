module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSliceRoof
public import HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
public import Mathlib.CategoryTheory.Functor.OfSequence
public import HigherToposTheory.Chapter3.MarkedSequentialLimitProjection
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSliceRoof
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentFatRefinement
import all HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpan
import all HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpRestriction
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {S : SSet.{u}} (K : ℕ ⥤ Over S)

private abbrev sharpStageBase (n : ℕ) := (K.obj n).left
private abbrev sharpStageLabel (n : ℕ) := (K.obj n).hom
private abbrev sharpStageStep (n : ℕ) : K.obj n ⟶ K.obj (n + 1) := K.map (homOfLE (Nat.le_succ n))

private abbrev StageDg (n : ℕ) := MarkedSimplicialPresheafDiagram (coherentRealization.obj (sharpStageBase K n))
private abbrev AmbientDg (S : SSet.{u}) := MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

variable (F G : AmbientDg S)
  [M : ∀ n, ModelCategory (StageDg K n)] [ModelCategory (AmbientDg S)] [ModelCategory MarkedSSet.{u}]

private abbrev StageFatResolution (n : ℕ) :=
  MarkedFatFibrantResolution (realizedLocalDiagram (sharpStageLabel K n) F)

private abbrev stageStepRealized (n : ℕ) :=
  realizedEdge_w (sharpStageStep K n).left (sharpStageLabel K (n + 1)) (sharpStageLabel K n)
    (Over.w (sharpStageStep K n))

private abbrev StageRefinementEdge (n : ℕ) (a : StageFatResolution K F n) (b : StageFatResolution K F (n + 1)) :=
  RefinedSharpLabelEdge (coherentRealization.map (sharpStageLabel K (n + 1)))
    (coherentRealization.map (sharpStageStep K n).left) (coherentRealization.map (sharpStageLabel K n))
    (stageStepRealized K n) F G a b

/-- A coherent sequence of the actual local bifibrant replacements and
their exact original label connectors. -/
private structure SequentialMarkedSharpRefinement where
  stage (n : ℕ) : StageFatResolution K F n
  edge (n : ℕ) : StageRefinementEdge K F G n (stage n) (stage (n + 1))

end
end HigherToposTheory
