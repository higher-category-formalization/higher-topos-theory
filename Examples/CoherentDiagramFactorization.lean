module

import HigherToposTheory.Chapter4.CoherentDiagramFactorization
import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels

/-!
The transformation below selects a point of a two-point endpoint in an
ordinary walking span, and then is factored on its coherent realization.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.CoherentDiagramFactorization

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _

private abbrev Point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev Two : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private def leg (b : Bool) : Point ⟶ Two where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private abbrev source := span (𝟙 Point) (𝟙 Point)
private abbrev target (b : Bool) := span (leg b) (𝟙 Point)

private def selection (b : Bool) : source ⟶ target b :=
  spanHomMk (𝟙 Point) (leg b) (𝟙 Point) (by simp) (by simp)

private abbrev augmentation := coherentRealizationOrdinaryAugmentation WalkingSpan

private def selectedDiagramMap (b : Bool) :=
  (restriction SSet.{0} augmentation).map (DiscreteIndex.enrichTransformation (selection b))

private theorem sm7 : PullbackComparisonModelAxiom (eHomFunctor SSet.{0} SSet.{0}) :=
  (pushoutProductModelAxiom_iff_pullbackComparison kanEnrichedTensors.tensorHomAdjunction).1
    (kanEnrichedTensors.isModelCompatible_iff.1 kanEnrichedTensors_isModelCompatible)

private abbrev replacement (b : Bool) :=
  HigherToposTheory.CoherentDiagramFactorization.factor (selectedDiagramMap b) sm7

private abbrev realizedVertex (j : WalkingSpan) :=
  LeanFormalizations.Quasicategories.RightMappingComparison.vertex coherentRealization
    coherentRealizationObjectsIso (X := nerve WalkingSpan) (nerveEquiv.symm j)

/-- The factored transformation recovers the selected vertex, which varies
with the label at the two-point endpoint. -/
theorem selectedPoint_survives_factorization (b : Bool) :
    HEq (component ((replacement b).i ≫ (replacement b).p) (realizedVertex .left)) (leg b) := by
  rw [(replacement b).fac]
  simp only [selectedDiagramMap, restriction_map_component,
    DiscreteIndex.enrichTransformation_component]
  have atLeft (j : WalkingSpan) (hj : j = .left) : HEq ((selection b).app j) (leg b) := by
    subst j
    rfl
  exact atLeft _ (coherentRealizationOrdinaryAugmentation_vertex WalkingSpan.left)

end

end HigherToposTheory.Examples.CoherentDiagramFactorization
