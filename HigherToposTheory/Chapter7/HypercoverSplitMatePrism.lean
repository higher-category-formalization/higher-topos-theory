module

import all HigherToposTheory.Chapter7.HypercoverSplitMateEvaluation
import all HigherToposTheory.Chapter7.HypercoverSplitMateRawStage
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! Keep the two specified stage triangles of the very same aligned
tetrahedron, together with the four diagram edges used by its prisms. -/

open CategoryTheory Opposite SSet
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex HypercoverDisplayedColimit HoyoisDegreeZero FilteredDiagonalBaseChange

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev originalPrismLocalVertex (a : Index (ObjectClass.split J X)) : spaces.{u + 1} _⦋0⦌ :=
  spacesValueUniverseLift.{u}.app (op ⦋0⦌)
    (ULift.up ((localDiagram M dM K).app (op ⦋0⦌) (stageVertex a)))

private abbrev LocalizationDiagramTetrahedron :=
  (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1}

structure SplitMateStagePrismFaces
    (m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K))
    (T : LocalizationDiagramTetrahedron (J := J) (X := X)) (a : Index (ObjectClass.split J X)) where
  diagonal : Edge (originalComparisonSource (J := J) (X := X) K) (originalPrismLocalVertex M dM K a)
  mateAugmentation : Edge.CompStruct m (originalStageAugmentation M dM K a) diagonal
  unitDiagonal : Edge.CompStruct (originalComponentLeg K a) diagonal (originalStageCoefficient M dM K a)
  mateAugmentation_eq :
    stdSimplex.δ 0 ≫ T ≫ stageEvaluation a = SSet.yonedaEquiv.symm mateAugmentation.simplex
  unitDiagonal_eq :
    stdSimplex.δ 2 ≫ T ≫ stageEvaluation a = SSet.yonedaEquiv.symm unitDiagonal.simplex

structure SplitMatePrismData
    (m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)) where
  T : LocalizationDiagramTetrahedron (J := J) (X := X)
  unit_eq : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ T =
    SSet.yonedaEquiv.symm (spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram K))).edge
  mate_eq : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ T =
    SSet.yonedaEquiv.symm (m.map (diagonalFunctor (largeComparisonIndex J X) spaces.{u + 1})).edge
  augmentation_eq : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ T =
    SSet.yonedaEquiv.symm (liftedAugmentationEdge M dM K).edge
  coefficient_eq : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ T =
    SSet.yonedaEquiv.symm (liftedCoefficientEdge M dM K).edge
  stage : ∀ a : Index (ObjectClass.split J X), SplitMateStagePrismFaces M dM K m T a

private theorem exists_splitMatePrismData
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J) :
    Nonempty (SplitMatePrismData M dM K (fullColimitComparison (J := J) (X := X) M dM hMcof hMw K)) := by
  classical
  let m := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K
  obtain ⟨T, hu, hm, hA, hC, faces⟩ := exists_evaluatedSplitMateTetrahedron (J := J) (X := X) M hMcof hMw dM K
  have stage (a : Index (ObjectClass.split J X)) : Nonempty (SplitMateStagePrismFaces M dM K m T a) := by
    obtain ⟨_, _, r, f₀, f₂, e₀, _, e₂, _⟩ := faces a
    exact ⟨⟨r, f₀, f₂, e₀, e₂⟩⟩
  exact ⟨⟨T, hu, hm, hA, hC, fun a => Classical.choice (stage a)⟩⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
