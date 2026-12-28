module

import all HigherToposTheory.Chapter7.ClassicalEtaleOriginalSourceCoefficientStage
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! The literal strict coefficient map on original zero-dimensional source representatives. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex CoherentHypercoverIndex HoyoisTestSpaceNaturality
  HoyoisDegreeZero HoyoisLocalizedComparison HypercoverZeroTensor

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private theorem strictStageCoefficient_onPoint {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (a : Index (ObjectClass.split J X)) (w : a.obj.left ⟶ originalCoefficient Y.obj) :
    (spacesHom (strictStageCoefficient f a)).hom.app (op ⦋0⦌) (originalComparisonStagePoint Y a w) =
      originalComparisonStagePoint Z a (w ≫ constantCoefficientDiagram C f) := by
  let P := simplicialPresheafMappingSpace a.obj.left (originalCoefficient Y.obj)
  let w₀ : ((SSet.uliftFunctor.{u+1,u}).obj P) _⦋0⦌ :=
    ULift.up (simplicialPresheafMappingVertexEquiv _ _ w)
  have h := congrArg (fun m : (SSet.uliftFunctor.{u+1,u}).obj P ⟶ _ ↦
    m.app (op ⦋0⦌) w₀) (strictStageCoefficient_raw f a)
  refine h.trans ?_
  apply congrArg ((rawToStage (largeStrictDiagram_stage Z a)).app (op ⦋0⦌))
  apply congrArg ULift.up
  change (simplicialPresheafMappingPostcomp a.obj.left (constantCoefficientDiagram C f)).app (op ⦋0⦌)
      (simplicialPresheafMappingVertexEquiv a.obj.left (originalCoefficient Y.obj) w) =
    simplicialPresheafMappingVertexEquiv a.obj.left (originalCoefficient Z.obj) (w ≫ constantCoefficientDiagram C f)
  rw [simplicialPresheafMappingVertexEquiv_apply, simplicialPresheafMappingVertexEquiv_apply]
  apply NatTrans.ext
  funext x
  ext n z
  rfl

private theorem strictStageCoefficient_onClass {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (a : Index (ObjectClass.split J X)) (w : a.obj.left ⟶ originalCoefficient Y.obj) :
    spacesπ₀.map (homMk (strictStageCoefficient f a)) (π₀.mk (originalComparisonStagePoint Y a w)) =
      π₀.mk (originalComparisonStagePoint Z a (w ≫ constantCoefficientDiagram C f)) := by
  rw [spacesπ₀_map_homMk, mapπ₀_mk, strictStageCoefficient_onPoint]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
