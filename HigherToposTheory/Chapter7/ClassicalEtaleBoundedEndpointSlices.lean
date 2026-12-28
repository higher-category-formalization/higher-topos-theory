module

import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedHomSlice
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all HigherToposTheory.Chapter7.HypercoverMappingFunctor
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart

/-! The original bounded cone bases at the two ends of the coherent chart comparison. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition HoyoisLocalizedComparison
  CartesianMonoidalCategory SliceClassification

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private theorem evaluatedBase_slice (Y : KanCat.{u}) :
    boundedSourceTestSlice J X Y ≫ uncurry (boundedMappingDiagram J X) =
      colimitConeDiagram (originalEvaluationCone J X Y) := by
  change _ = simplicialRightConeDiagram.app _ ≫
    (boundedMappingCone J X ≫ evalAtVertex (spaces.ofKan Y) spaces.{u})
  rw [boundedMappingCone_eval_base, comp_evalAtVertex, boundedMappingDiagram, transposeFamily, uncurry_curry]
  rw [← Category.assoc]
  apply congrArg (· ≫ uncurry (boundedCorepresentables J X))
  unfold boundedSourceTestSlice
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [Category.assoc, braiding_hom_fst, braiding_hom_snd, lift_fst, lift_snd]

private theorem liftedEvaluatedBase_slice (Y : KanCat.{u}) :
    strictSlice J (X := X) Y ≫ UL.map (uncurry (boundedMappingDiagram J X)) ≫
      spacesValueUniverseLift.{u} =
      colimitConeDiagram (liftedOriginalEvaluationCone J X Y) := by
  rw [liftedOriginalEvaluationCone, liftedEvaluationBase, strictSlice, ← Functor.map_comp_assoc,
    evaluatedBase_slice]

private theorem boundedSourceBase_slice (Y : KanCat.{u}) :
    UL.map (boundedInclusionOp J X ≫ mappingSpaces (constantCoefficient Y.obj)) ≫
      spacesValueUniverseLift.{u} = colimitConeDiagram (boundedSourceCone J X Y) := by
  rw [boundedSourceCone_base, Functor.map_comp, Category.assoc]

end

end HigherToposTheory.HoyoisTestSpaceNaturality
