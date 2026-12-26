module

import HigherToposTheory.Chapter4.OrdinaryCofibrantStrictification
import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-!
The strict diagram produced from a walking span with a chosen map from
one point to two points has different component sets at those objects.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.OrdinaryCofibrantStrictification

namespace HigherToposTheory.Examples.OrdinaryCofibrantStrictification

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} := enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _

private abbrev Point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev Two : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private def leg (b : Bool) : Point ⟶ Two where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private abbrev augmentation := coherentRealizationOrdinaryAugmentation WalkingSpan
private abbrev diagram (b : Bool) := span (leg b) (𝟙 Point)
private abbrev coherent (b : Bool) :=
  (restriction SSet.{0} augmentation).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich (diagram b)))

private def result (b : Bool) : Result (coherent b) :=
  strictification kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    (coherent b) (fun _ ↦ (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

private def componentsEquiv {X Y : SSet.{0}} (f : X ⟶ Y) (h : WeakEquivalence f) : X.π₀ ≃ Y.π₀ :=
  Equiv.ofBijective _ ((isIso_iff_bijective (π₀Functor.map f)).1
    (simplicialGeometricWeakEquivalences_invertedBy_components f ((weakEquivalence_iff f).1 h)))

private def compareComponents (b : Bool) (j : WalkingSpan) :
    ((diagram b).obj j).π₀ ≃ ((result b).strict.obj j).π₀ := by
  let c := LeanFormalizations.Quasicategories.RightMappingComparison.vertex coherentRealization
    coherentRealizationObjectsIso (X := nerve WalkingSpan) (nerveEquiv.symm j)
  let r := result b
  let l := componentsEquiv (component r.span.left c) (r.span.weak_left c)
  let g := componentsEquiv (component r.span.right c) (r.span.weak_right c)
  have e : (augmentation.obj c : WalkingSpan) = j := coherentRealizationOrdinaryAugmentation_vertex j
  change ((diagram b).obj j).π₀ ≃ (r.strict.obj j).π₀
  rw [← e]
  exact l.symm.trans g

/-- The strict output has two components at the left endpoint and one
at the apex, so it cannot have isomorphic values at the two objects. -/
theorem strictValues_differ (b : Bool) :
    IsEmpty ((result b).strict.obj WalkingSpan.left ≅ (result b).strict.obj WalkingSpan.zero) := by
  refine ⟨fun e ↦ ?_⟩
  let h : Bool ≃ PUnit :=
    (π₀DiscreteKanEquiv Bool).symm.trans ((compareComponents b WalkingSpan.left).trans
      ((π₀Functor.mapIso e).toEquiv.trans ((compareComponents b WalkingSpan.zero).symm.trans
        (π₀DiscreteKanEquiv PUnit))))
  exact Bool.false_ne_true (h.injective (Subsingleton.elim (h false) (h true)))

end

end HigherToposTheory.Examples.OrdinaryCofibrantStrictification
