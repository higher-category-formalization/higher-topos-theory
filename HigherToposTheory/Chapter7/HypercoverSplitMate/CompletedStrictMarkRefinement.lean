module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.CompletedStrictTargetPath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalTargetRefinement
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! Read the refined strict mark after its endpoint casts in the same
completed target chart as the anchor path. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HypercoverIndex LocalModelStructure
open HoyoisDegreeZero

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

private theorem completedStrictMarkRefinement
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
    (K : KanCat.{u}) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)
    {x y : (simplicialPresheafMappingSpace b.obj.left (localCoefficient M dM K.obj)) _⦋0⦌}
    {x' y' : (simplicialPresheafMappingSpace a.obj.left (localCoefficient M dM K.obj)) _⦋0⦌}
    (s : Edge x y) (s' : Edge x' y')
    (h : s'.edge = (s.map (simplicialPresheafMappingPrecomp (localCoefficient M dM K.obj) r.hom.left)).edge) :
    (((edgeULiftUp.{u + 1} s).map (rawLocalStage M dM K b)).map
      (spacesHom (targetRefinement M dM K r)).hom).edge =
    ((edgeULiftUp.{u + 1} s').map (rawLocalStage M dM K a)).edge :=
  (completedStrictTargetPath_refinement M dM K r s).trans
    (congrArg (fun z => (rawLocalStage M dM K a).app (op ⦋1⦌) (ULift.up z)) h.symm)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
