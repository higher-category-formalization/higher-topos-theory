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
public import HigherToposTheory.Chapter3.MarkedSharpRestrictedSequentialLabel
import all HigherToposTheory.Chapter3.MarkedSharpRestrictedSequentialLabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedPresheafBarRealizedFatContinuity
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedDerivedSharpExcision
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatFunctor
import all HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpRestriction
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit

public import HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {S : SSet.{u}} (K : ℕ ⥤ Over S) (F G : AmbientDg S)
  [M : ∀ n, ModelCategory (StageDg K n)] [ModelCategory (AmbientDg S)] [ModelCategory MarkedSSet.{u}]

variable (R : SequentialMarkedSharpRefinement K F G)

private abbrev sequentialRefinedSharpTransition (n : ℕ) :=
  sharpLabelEdgeMap (coherentRealization.map (sharpStageLabel K (n + 1)))
    (coherentRealization.map (sharpStageStep K n).left) (coherentRealization.map (sharpStageLabel K n))
    (stageStepRealized K n) G (R.edge n).connector

private abbrev sequentialRefinedSliceTransition (n : ℕ) :=
  refinedSharpSliceRestriction (sharpStageStep K n).left
    (R.stage (n + 1)).obj (realizedLocalDiagram (sharpStageLabel K (n + 1)) G)
    (R.stage n).obj (realizedLocalDiagram (sharpStageLabel K n) G) (R.edge n).connector
    ((sharpLabelTargetIso (coherentRealization.map (sharpStageLabel K (n + 1)))
      (coherentRealization.map (sharpStageStep K n).left) (coherentRealization.map (sharpStageLabel K n))
      (stageStepRealized K n) G).hom)

/-- The actual inverse marked sharp diagram and the inverse sharp diagram
of its original slice unstraightenings. -/
private abbrev sequentialRefinedSharpTower :=
  Functor.ofOpSequence
    (X := fun n ↦ markedSharpDiagramEnd (R.stage n).obj (realizedLocalDiagram (sharpStageLabel K n) G))
    (fun n ↦ sequentialRefinedSharpTransition K F G R n)

private abbrev sequentialRefinedSliceTower :=
  Functor.ofOpSequence (X := fun n ↦ (sharpMapOver (unstraightenedGlobal (R.stage n).obj)
    (unstraightenedLocal (sharpStageLabel K n) G) : SSet.{u}))
    (fun n ↦ sequentialRefinedSliceTransition K F G R n)

private def sequentialRefinedSharpComparison :
    sequentialRefinedSharpTower K F G R ⟶ sequentialRefinedSliceTower K F G R :=
  NatTrans.ofOpSequence
    (fun n ↦ coherentMarkedUnstraighteningOriginalSharpEnd (R.stage n).obj
      (realizedLocalDiagram (sharpStageLabel K n) G))
    (fun n ↦ by
      unfold sequentialRefinedSharpTower sequentialRefinedSliceTower
      simp only [Functor.ofOpSequence_map_homOfLE_succ]
      exact originalSharpEnd_realizedLabelEdge _ _ _ (Over.w (sharpStageStep K n)) G (R.edge n).connector)

private abbrev sequentialOriginalSharpTower :=
  K.op ⋙ restrictedRealizedLabelSharp F G

omit M [ModelCategory (AmbientDg S)] [ModelCategory MarkedSSet.{u}] in
private theorem sequentialOriginalSharpTransition_eq (n : ℕ) :
    sequentialPredecessorMap (sequentialOriginalSharpTower K F G) n =
      markedRestrictedFatSharpEndLabelMap F G
        (Over.homMk (coherentRealization.map (sharpStageStep K n).left) (stageStepRealized K n) :
          Over.mk (coherentRealization.map (sharpStageLabel K n)) ⟶
            Over.mk (coherentRealization.map (sharpStageLabel K (n + 1)))) :=
  restrictedRealizedLabelSharp_map F G (sharpStageStep K n)

private def sequentialOriginalSharpRoof :
    sequentialRefinedSharpTower K F G R ⟶ sequentialOriginalSharpTower K F G :=
  NatTrans.ofOpSequence
    (fun n ↦ refinedEndRoof (coherentRealization.map (sharpStageLabel K n)) F G (R.stage n))
    (fun n ↦ by
      change (sequentialRefinedSharpTower K F G R).map (homOfLE (n.le_add_right 1)).op ≫ _ =
        _ ≫ sequentialPredecessorMap (sequentialOriginalSharpTower K F G) n
      rw [sequentialOriginalSharpTransition_eq K F G]
      unfold sequentialRefinedSharpTower
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact (R.edge n).fat_natural.symm)

end
end HigherToposTheory
