module

public import HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
public import HigherToposTheory.Chapter3.MarkedSharpOriginalSliceSource
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
import all HigherToposTheory.Chapter3.MarkedSharpOriginalSliceSource
import all HigherToposTheory.Chapter3.MarkedSharpOriginalApexNaturality
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSliceRoof
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedSliceSharpContinuousLimits

section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {S : SSet.{u}} (K : ℕ ⥤ Over S) (F G : AmbientDg S)
  [M : ∀ n, ModelCategory (StageDg K n)] [ModelCategory (AmbientDg S)] [ModelCategory MarkedSSet.{u}]
  (R : SequentialMarkedSharpRefinement K F G)

private abbrev sequentialOriginalSliceTower :=
  K.op ⋙ sharpSourceHom (unstraightenedGlobal F) (unstraightenedGlobal G)

private abbrev sequentialOriginalSliceRoofVertex (n : ℕ) :=
  (originalSliceSourceComparison (sharpStageLabel K n) F G).hom ≫
    sharpMapOverPrecomp ((markedUn (S := sharpStageBase K n)).map (R.stage n).projection)
      (unstraightenedLocal (sharpStageLabel K n) G)

omit [ModelCategory (AmbientDg S)] [ModelCategory MarkedSSet.{u}] in
private theorem sequentialOriginalSliceRoof_natural (n : ℕ) :
    sequentialPredecessorMap (sequentialOriginalSliceTower K F G) n ≫
      sequentialOriginalSliceRoofVertex K F G R n =
    sequentialOriginalSliceRoofVertex K F G R (n + 1) ≫ sequentialRefinedSliceTransition K F G R n := by
  let p := sharpStageStep K n
  let g := sharpStageLabel K (n + 1)
  let a := sharpStageLabel K n
  let w : p.left ≫ g = a := Over.w p
  let X := unstraightenedGlobal F
  let Y := unstraightenedGlobal G
  let r := originalLocalSliceEdge p.left g a w F G
  let e := originalSliceSourceComparison g F G
  let e' := originalSliceSourceComparison a F G
  let b := sequentialPredecessorMap (sequentialOriginalSliceTower K F G) n
  let f := sharpMapOverPrecomp ((markedUn (S := sharpStageBase K (n + 1))).map (R.stage (n + 1)).projection)
    (unstraightenedLocal g G)
  let f' := sharpMapOverPrecomp ((markedUn (S := sharpStageBase K n)).map (R.stage n).projection)
    (unstraightenedLocal a G)
  let c := sequentialRefinedSliceTransition K F G R n
  have h : (Over.homMk p.left w : Over.mk a ⟶ Over.mk g) = p := Over.OverMorphism.ext rfl
  have h₀ : b ≫ e'.hom = e.hom ≫ r := by
    change sharpMapOverPrecomp ((sharpMappingSource X).map p) Y ≫ e'.hom = _
    rw [← h]
    exact originalSliceSourceComparison_natural g F G p.left a w
  have h₁ : r ≫ f' = f ≫ c :=
    originalLocalSliceEdge_refinementRoof p.left g a w F G (R.stage n).projection
      (R.stage (n + 1)).projection (R.edge n).connector (R.edge n).projection_natural
  change b ≫ (e'.hom ≫ f') = (e.hom ≫ f) ≫ c
  rw [← Category.assoc, h₀, Category.assoc, h₁, ← Category.assoc]

private def sequentialOriginalSliceRoof :
    sequentialOriginalSliceTower K F G ⟶ sequentialRefinedSliceTower K F G R :=
  NatTrans.ofOpSequence (sequentialOriginalSliceRoofVertex K F G R) (fun n ↦ by
    change sequentialPredecessorMap (sequentialOriginalSliceTower K F G) n ≫
        sequentialOriginalSliceRoofVertex K F G R n =
      sequentialOriginalSliceRoofVertex K F G R (n + 1) ≫
        (sequentialRefinedSliceTower K F G R).map (homOfLE (n.le_add_right 1)).op
    unfold sequentialRefinedSliceTower
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact sequentialOriginalSliceRoof_natural K F G R n)

private abbrev sequentialRefinedSharpApexLeg (n : ℕ) :=
  sharpEndDirectRefinement (coherentRealization.map (sharpStageLabel K n)) G (R.stage n).projection

private def sequentialRefinedSharpApexCone : Cone (sequentialRefinedSharpTower K F G R) where
  pt := markedSharpDiagramEnd F G
  π := NatTrans.ofOpSequence (sequentialRefinedSharpApexLeg K F G R) (fun n ↦ by
    change 𝟙 _ ≫ sequentialRefinedSharpApexLeg K F G R n =
      sequentialRefinedSharpApexLeg K F G R (n + 1) ≫
        (sequentialRefinedSharpTower K F G R).map (homOfLE (n.le_add_right 1)).op
    unfold sequentialRefinedSharpTower
    rw [Category.id_comp, Functor.ofOpSequence_map_homOfLE_succ]
    exact (R.edge n).source_natural.symm)

omit [ModelCategory (AmbientDg S)] [ModelCategory MarkedSSet.{u}] in
private theorem sequentialRefinedSharpApexLeg_comparison (n : ℕ) :
    sequentialRefinedSharpApexLeg K F G R n ≫ (sequentialRefinedSharpComparison K F G R).app (op n) =
      coherentMarkedUnstraighteningOriginalSharpEnd F G ≫
        originalDirectSliceRestriction (sharpStageLabel K n) F G ≫
          sharpMapOverPrecomp ((markedUn (S := sharpStageBase K n)).map (R.stage n).projection)
            (unstraightenedLocal (sharpStageLabel K n) G) :=
  originalSharpApexRestriction_natural (sharpStageLabel K n) F G (R.stage n).obj (R.stage n).projection

end
end HigherToposTheory
