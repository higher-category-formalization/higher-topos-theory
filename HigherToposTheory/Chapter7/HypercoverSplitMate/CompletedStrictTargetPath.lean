module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalTargetRefinement
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! The whole marked path in the original local replacement commutes with
the native lifted target refinement. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HypercoverIndex LocalModelStructure HoyoisDegreeZero

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

/-- Reading the original path at the refined stage is exactly restriction
after reading it at the original stage. The equation preserves the entire
simplex, so it applies with the endpoint identifications of the strict mark. -/
private theorem completedStrictTargetPath_refinement {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)
    {x y : (simplicialPresheafMappingSpace b.obj.left (localCoefficient M dM K.obj)) _⦋0⦌}
    (h : Edge x y) :
    (((edgeULiftUp.{u + 1} h).map (rawLocalStage M dM K b)).map
      (spacesHom (targetRefinement M dM K r)).hom).edge =
    ((edgeULiftUp.{u + 1}
      (h.map (simplicialPresheafMappingPrecomp (localCoefficient M dM K.obj) r.hom.left))).map
        (rawLocalStage M dM K a)).edge := by
  exact congrArg (fun f => f.app (op ⦋1⦌) (ULift.up h.edge)) (targetRefinement_raw M dM K r)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
