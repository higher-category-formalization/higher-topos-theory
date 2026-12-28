module

import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismOriginalWhiskers

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement

/-! Read the two whiskered ends, the moving unit face, and the actual
target refinement edge on the two prisms of the chosen tetrahedron. -/

open CategoryTheory Opposite SSet
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex FilteredDiagonalBaseChange

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}
  {m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)}
  (P : SplitMatePrismData M dM K m) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)

private abbrev originalMiddlePrism := localizationFacePrism P.T r 2
private abbrev originalMatePrism := localizationFacePrism P.T r 0

private theorem originalMiddlePrism_lower :
    stdSimplex.δ (3 : Fin 4) ≫ prismSimplex (2 : Fin 3) ≫ originalMiddlePrism P r =
      SSet.yonedaEquiv.symm (P.stage b).unitDiagonal.simplex :=
  (localizationPrismTetrahedron_endpoints P.T r 2).1.trans (P.stage b).unitDiagonal_eq

private theorem originalMiddlePrism_upper :
    stdSimplex.δ (0 : Fin 4) ≫ prismSimplex (0 : Fin 3) ≫ originalMiddlePrism P r =
      SSet.yonedaEquiv.symm (P.stage a).unitDiagonal.simplex :=
  (localizationPrismTetrahedron_endpoints P.T r 2).2.trans (P.stage a).unitDiagonal_eq

private theorem originalMatePrism_lower :
    stdSimplex.δ (3 : Fin 4) ≫ prismSimplex (2 : Fin 3) ≫ originalMatePrism P r =
      SSet.yonedaEquiv.symm (P.stage b).mateAugmentation.simplex :=
  (localizationPrismTetrahedron_endpoints P.T r 0).1.trans (P.stage b).mateAugmentation_eq

private theorem originalMatePrism_upper :
    stdSimplex.δ (0 : Fin 4) ≫ prismSimplex (0 : Fin 3) ≫ originalMatePrism P r =
      SSet.yonedaEquiv.symm (P.stage a).mateAugmentation.simplex :=
  (localizationPrismTetrahedron_endpoints P.T r 0).2.trans (P.stage a).mateAugmentation_eq

private theorem originalMiddlePrism_sourceTriangle :
    stdSimplex.δ (3 : Fin 4) ≫ prismSimplex (0 : Fin 3) ≫ originalMiddlePrism P r =
      SSet.yonedaEquiv.symm (originalSourceConeTriangle K r).simplex := by
  have hh := localizationPrismTetrahedron_lateral P.T r 2 2 0
  exact hh.trans (localizationPrism_unitSides K P.T P.unit_eq r).1

private theorem originalMiddlePrism_refinedDiagonal :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ prismSimplex (0 : Fin 3) ≫
      originalMiddlePrism P r = SSet.yonedaEquiv.symm (P.stage a).diagonal.edge := by
  have h := localizationPrismWhisker_last_horizontal P.T r 2 0
  change stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ prismSimplex (0 : Fin 3) ≫
    originalMiddlePrism P r = _ at h
  exact h.trans (tetrahedronFaceEdge (P.T ≫ stageEvaluation a) 2 0
    (P.stage a).unitDiagonal_eq (P.stage a).unitDiagonal.d₀)

private theorem originalMiddlePrism_targetRefinement :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ prismSimplex (2 : Fin 3) ≫
      originalMiddlePrism P r = SSet.yonedaEquiv.symm (targetRefinement M dM K r).edge := by
  apply localizationPrism_whiskerTarget M dM K P.T 1 rfl _ r
  refine ⟨_, liftedCoefficientEdge M dM K, ?_⟩
  have h : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4) =
      (SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4) :
        (Δ[1] : SSet.{u + 2}) ⟶ Δ[3]) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  rw [← Category.assoc, h, Category.assoc]
  exact P.coefficient_eq

private theorem originalMatePrism_targetRefinement :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ prismSimplex (2 : Fin 3) ≫
      originalMatePrism P r = SSet.yonedaEquiv.symm (targetRefinement M dM K r).edge :=
  localizationPrism_whiskerTarget M dM K P.T 0 rfl
    ⟨_, liftedAugmentationEdge M dM K, P.augmentation_eq⟩ r

end

end HigherToposTheory.HoyoisEquivalenceRecognition
