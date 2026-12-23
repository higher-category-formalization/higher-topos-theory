module

public import HigherToposTheory.Chapter3.MarkedSharpSequentialSliceComparison
public import HigherToposTheory.Chapter3.SequentialKanLimitComparison
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
import all HigherToposTheory.Chapter3.MarkedSharpSequentialSliceComparison
import all HigherToposTheory.Chapter3.MarkedSharpRestrictedSequentialLabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedPresheafBarOriginalFatRelabelCofibration
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedDerivedSharpExcision
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndColimits
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalMatchingLimit
import all HigherToposTheory.Chapter3.MarkedSliceSharpContinuousLimits
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentFatCartesian

public import HigherToposTheory.Chapter3.MarkedSharpSequentialOriginalLimits
import all HigherToposTheory.Chapter3.MarkedSharpSequentialOriginalLimits

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {S : SSet.{u}} (K : ℕ ⥤ Over S) (F G : AmbientDg S)

private theorem kanComplex_sequentialOriginalSharpTower [ModelCategory MarkedSSet.{u}] [ModelCategory (AmbientDg S)]
    [IsFibrant G] (hPC : cofibrations (AmbientDg S) = projectiveCofibrations (coherentRealization.obj S))
    (hPF : fibrations (AmbientDg S) = projectiveFibrations (coherentRealization.obj S)) (n : ℕ) :
    ((sequentialOriginalSharpTower K F G).obj (op n)).KanComplex :=
  kanComplex_markedRestrictedFatSharpEnd F G (coherentRealization.map (sharpStageLabel K n)) hPC hPF

private theorem fibration_markedRestrictedFatRelabel
    {A B D : SmallSimplicialCategory.{u}} (F G : MarkedSimplicialPresheafDiagram D)
    [HasTerminal (MarkedSimplicialPresheafDiagram D)]
    {a : A ⟶ D} {b : B ⟶ D} (p : Over.mk a ⟶ Over.mk b)
    (hp : projectiveCofibrations D (relativeExtendedFatLabelMap F p))
    (hG : projectiveFibrations D (terminal.from G)) :
    Fibration (markedRestrictedFatSharpEndLabelMap F G p) := by
  let e := markedRestrictedFatSharpEndIso b F G
  let f := markedRestrictedFatSharpEndIso a F G
  let m := markedSharpEndPrecomp (relativeExtendedFatLabelMap F p) G
  let : Fibration m := fibration_markedSharpEndPrecomp _ hp G hG
  change Fibration (e.inv ≫ m ≫ f.hom)
  infer_instance

private theorem fibration_sequentialOriginalSharpTower [ModelCategory (AmbientDg S)]
    [IsFibrant G] (hPF : fibrations (AmbientDg S) = projectiveFibrations (coherentRealization.obj S))
    (n : ℕ) (h : Mono (sharpStageStep K n).left) :
    Fibration (sequentialPredecessorMap (sequentialOriginalSharpTower K F G) n) := by
  let D := coherentRealization.obj S
  let p := sharpStageStep K n
  let a := coherentRealization.map (sharpStageLabel K n)
  let b := coherentRealization.map (sharpStageLabel K (n + 1))
  let z : Over.mk a ⟶ Over.mk b := Over.homMk (coherentRealization.map p.left) (stageStepRealized K n)
  let : Mono p.left := h
  have hR : projectiveCofibrations D (relativeExtendedFatLabelMap F z) :=
    projectiveCofibrations_relativeExtendedFatLabelDiagram_realization F p.left b a (stageStepRealized K n)
  have hG : projectiveFibrations D (terminal.from G) := hPF ▸ mem_fibrations (terminal.from G)
  have hEq : sequentialPredecessorMap (sequentialOriginalSharpTower K F G) n =
      markedRestrictedFatSharpEndLabelMap F G z := sequentialOriginalSharpTransition_eq K F G n
  exact hEq.symm ▸ fibration_markedRestrictedFatRelabel F G z hR hG

private def isLimit_sequentialOriginalSliceTower {c : Cocone K} (hc : IsColimit c) :
    IsLimit ((sharpSourceHom (unstraightenedGlobal F) (unstraightenedGlobal G)).mapCone c.op) :=
  isLimit_sharpSourceHom_of_isColimit (unstraightenedGlobal F) (unstraightenedGlobal G) K hc

private theorem kanComplex_sequentialOriginalSliceTower
    (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom) (n : ℕ) :
    ((sequentialOriginalSliceTower K F G).obj (op n)).KanComplex :=
  (isGreatest_kanSubcomplex_sharpMapOver ((sharpMappingSource (unstraightenedGlobal F)).obj (K.obj n)) hG).1

private theorem fibration_sequentialOriginalSliceTower
    (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom) (n : ℕ) (h : Mono (sharpStageStep K n).left) :
    Fibration (sequentialPredecessorMap (sequentialOriginalSliceTower K F G) n) := by
  let X := unstraightenedGlobal F
  let Y := unstraightenedGlobal G
  let p := (sharpMappingSource X).map (sharpStageStep K n)
  have hp : Mono p.left := mono_sharpMappingSource_map_left X _ h
  have hc : MarkedSSet.cofibrations p.left := (cofibrations_iff _).2 ((forget.mono_map_iff_mono _).2 hp)
  exact fibration_sharpMapOverPrecomp p hc hG

end
end HigherToposTheory
