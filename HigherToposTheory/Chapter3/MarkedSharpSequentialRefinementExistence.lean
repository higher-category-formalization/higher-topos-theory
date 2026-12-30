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

public import HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement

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

private def chooseSequentialMarkedSharpRefinement
    (hMW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (hFP : fibrations (AmbientDg S) = projectiveFibrations (coherentRealization.obj S))
    (hC : ∀ n, cofibrations (StageDg K n) = projectiveCofibrations (coherentRealization.obj (sharpStageBase K n)))
    (hW : ∀ n, weakEquivalences (StageDg K n) = projectiveWeakEquivalences (coherentRealization.obj (sharpStageBase K n)))
    (hF : ∀ n, fibrations (StageDg K n) = projectiveFibrations (coherentRealization.obj (sharpStageBase K n)))
    [IsFibrant F] : SequentialMarkedSharpRefinement K F G := by
  have hFn (n : ℕ) : IsFibrant (realizedLocalDiagram (sharpStageLabel K n) F) :=
    isFibrant_restrict_of_originalClasses _ hMF (hF n) hFP F
  let step (n : ℕ) (a : StageFatResolution K F n) :
      Σ b : StageFatResolution K F (n + 1), StageRefinementEdge K F G n a b := by
    letI := hFn (n + 1)
    exact refineSharpLabelEdge _ _ _ (stageStepRealized K n) F G
      hMW (hC n) (hC (n + 1)) (hF n) (hF (n + 1)) (hW (n + 1)) a
  let d : ∀ n : ℕ, StageFatResolution K F n :=
    Nat.rec (letI := hFn 0; resolveMarkedFatBar (hC 0) (hW 0) hMW _) (fun n a ↦ (step n a).1)
  exact ⟨d, fun n ↦ (step n (d n)).2⟩

end
end HigherToposTheory
