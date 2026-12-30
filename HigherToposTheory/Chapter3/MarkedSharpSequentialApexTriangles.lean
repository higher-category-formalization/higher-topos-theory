module

public import HigherToposTheory.Chapter3.MarkedSharpSequentialOriginalStageFibrations
public import HigherToposTheory.Chapter3.MarkedSharpSequentialOriginalLimits
public import HigherToposTheory.Chapter3.MarkedSharpSequentialFatApex
public import HigherToposTheory.Chapter3.MarkedSharpAttachmentDescent
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinementExistence
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
import all HigherToposTheory.Chapter3.MarkedSharpSequentialSliceComparison
import all HigherToposTheory.Chapter3.MarkedSharpSequentialOriginalStageFibrations
import all HigherToposTheory.Chapter3.MarkedSharpSequentialOriginalLimits
import all HigherToposTheory.Chapter3.MarkedSharpSequentialFatApex
import all HigherToposTheory.Chapter3.MarkedSharpRestrictedSequentialLabel
import all HigherToposTheory.Chapter3.MarkedSharpOriginalApexNaturality
import all HigherToposTheory.Chapter3.MarkedSharpOriginalSliceSource
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentDescent
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentModelData
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedSliceSharpContinuousLimits

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {S : SSet.{u}} (K : ℕ ⥤ Over S)
  (ι : K ⟶ (Functor.const ℕ).obj (Over.mk (𝟙 S)))
  (F G : AmbientDg S)

private theorem sequentialApexOverLeg_eq (n : ℕ) :
    ι.app n = (Over.homMk (sharpStageLabel K n) (Category.comp_id _) :
      K.obj n ⟶ Over.mk (𝟙 S)) :=
  Over.OverMorphism.ext ((Category.comp_id (ι.app n).left).symm.trans (Over.w (ι.app n)))

variable [ModelCategory MarkedSSet.{u}]
  [ModelCategory (AmbientDg S)] [M : ∀ n, ModelCategory (StageDg K n)]
  (R : SequentialMarkedSharpRefinement K F G)

omit [ModelCategory MarkedSSet.{u}] [ModelCategory (AmbientDg S)] in
private def sequentialFatConeApex :
    markedSharpDiagramEnd F G ⟶
      ((restrictedRealizedLabelSharp F G).mapCone (Cocone.mk (Over.mk (𝟙 S)) ι).op).pt :=
  originalFatApexMap F G (coherentRealization.map (𝟙 S)) (coherentRealization.map_id S)

omit [ModelCategory MarkedSSet.{u}] [ModelCategory (AmbientDg S)] in
private theorem sequentialFatApexTriangle (n : ℕᵒᵖ) :
    sequentialFatConeApex K ι F G ≫
      ((restrictedRealizedLabelSharp F G).mapCone (Cocone.mk (Over.mk (𝟙 S)) ι).op).π.app n =
        (sequentialRefinedSharpApexCone K F G R).π.app n ≫ (sequentialOriginalSharpRoof K F G R).app n := by
  let j := coherentRealization.map (sharpStageLabel K n.unop)
  let b := coherentRealization.map (𝟙 S)
  let p : K.obj n.unop ⟶ Over.mk (𝟙 S) := Over.homMk (sharpStageLabel K n.unop) (Category.comp_id _)
  let T := restrictedRealizedLabelSharp F G
  let a := originalFatApexMap F G b (coherentRealization.map_id S)
  have h : j ≫ b = j := (coherentRealization.map_comp _ _).symm.trans
    (congrArg coherentRealization.map (Category.comp_id _))
  let q : Over.mk j ⟶ Over.mk b := Over.homMk j h
  have hm : T.map p.op = markedRestrictedFatSharpEndLabelMap F G q := restrictedRealizedLabelSharp_map F G p
  have h₁ : T.map (ι.app n.unop).op = T.map p.op :=
    congrArg (fun x : K.obj n.unop ⟶ Over.mk (𝟙 S) ↦ T.map x.op) (sequentialApexOverLeg_eq K ι n.unop)
  let C := T.mapCone (Cocone.mk (Over.mk (𝟙 S)) ι).op
  have hπ : C.π.app n = T.map (ι.app n.unop).op := rfl
  have hL : sequentialFatConeApex K ι F G = a := rfl
  have hR : (sequentialRefinedSharpApexCone K F G R).π.app n ≫ (sequentialOriginalSharpRoof K F G R).app n =
      sharpEndDirectRefinement j G (R.stage n.unop).projection ≫ refinedEndRoof j F G (R.stage n.unop) := rfl
  exact (congrArg₂ (· ≫ ·) hL (hπ.trans (h₁.trans hm))).trans
    ((originalFatApexMap_natural F G j b (coherentRealization.map_id S) h (R.stage n.unop)).trans hR.symm)

omit [ModelCategory MarkedSSet.{u}] [ModelCategory (AmbientDg S)] in
private theorem sequentialSliceApexTriangle (n : ℕ) :
    (originalSliceTopSourceComparison F G).hom ≫
      (sharpSourceHom (unstraightenedGlobal F) (unstraightenedGlobal G)).map (ι.app n).op ≫
        (sequentialOriginalSliceRoof K F G R).app (op n) =
    originalDirectSliceRestriction (sharpStageLabel K n) F G ≫
      sharpMapOverPrecomp ((markedUn (S := sharpStageBase K n)).map (R.stage n).projection)
        (unstraightenedLocal (sharpStageLabel K n) G) := by
  let X := unstraightenedGlobal F
  let Y := unstraightenedGlobal G
  let g := sharpStageLabel K n
  let a := (originalSliceTopSourceComparison F G).hom
  let b := sharpMapOverPrecomp ((sharpMappingSource X).map (ι.app n)) Y
  let e := (originalSliceSourceComparison g F G).hom
  let m := sharpMapOverPrecomp ((markedUn (S := sharpStageBase K n)).map (R.stage n).projection)
    (unstraightenedLocal g G)
  have h : a ≫ b ≫ e = originalDirectSliceRestriction g F G := by
    dsimp only [b]
    rw [sequentialApexOverLeg_eq K ι n]
    exact originalSliceTopSourceComparison_natural g F G
  change a ≫ b ≫ e ≫ m = _
  rw [← Category.assoc b, ← Category.assoc a, h]

end
end HigherToposTheory
