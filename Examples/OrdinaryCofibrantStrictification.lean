module

import HigherToposTheory.Chapter4.WeightedStrictificationLifting
import HigherToposTheory.Chapter4.EnrichedChunkPathObject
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

/-- The natural lifting test applies to a product cover of the strict walking
span. Its covering diagram still has different component sets at the left
endpoint and the apex. -/
theorem strictLift_has_moving_cover (b : Bool) :
    ∃ (Q : WalkingSpan ⥤ SSet.{0}) (q : Q ⟶ (result b).strict)
      (l : (result b).strict ⟶ Q),
      l ≫ q = 𝟙 _ ∧ IsEmpty (Q.obj WalkingSpan.left ≅ Q.obj WalkingSpan.zero) := by
  let d := MorphismProperty.factorizationData (cofibrations SSet.{0})
    (trivialFibrations SSet.{0}) (terminal.from Two)
  let Y := (result b).strict
  let Q : WalkingSpan ⥤ SSet.{0} :=
    { obj := fun j ↦ Y.obj j ⨯ d.Z
      map := fun f ↦ prod.map (Y.map f) (𝟙 d.Z)
      map_id := fun j ↦ by rw [Y.map_id, prod.map_id_id]
      map_comp := fun f g ↦ by
        apply prod.hom_ext <;> simp [Y.map_comp] }
  let q : Q ⟶ Y :=
    { app := fun _ ↦ prod.fst
      naturality := fun _ _ _ ↦ prod.map_fst _ _ }
  have hq (j : WalkingSpan) : trivialFibrations SSet.{0} (q.app j) := by
    have hd : d.p = terminal.from d.Z := terminal.hom_ext _ _
    exact (trivialFibrations SSet.{0}).of_isPullback
      (IsPullback.of_hasBinaryProduct' (Y.obj j) d.Z).flip (hd ▸ d.hp)
  obtain ⟨l, hl⟩ := strictification_exists_lift kanEnrichedTensors kanEnrichedCotensors
    kanEnrichedTensors_isModelCompatible (coherent b)
    (fun _ ↦ (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance) q
    (fun j x ↦ by
      let := (SSet.modelCategoryQuillen.cofibration_iff _).2
        (inferInstance : Mono (initial.to ((coherent b).toEnrichedFunctor.obj x)))
      let := ((mem_trivialFibrations_iff _).1 (hq j)).1
      let := ((mem_trivialFibrations_iff _).1 (hq j)).2
      exact EnrichedChunkPathObject.post_trivialFibration kanEnrichedTensors kanEnrichedCotensors
        kanEnrichedTensors_isModelCompatible _ (q.app j)) (𝟙 Y)
  refine ⟨Q, q, l, hl, ⟨fun e ↦ ?_⟩⟩
  let components (j : WalkingSpan) :=
    (componentsEquiv (q.app j) ((mem_trivialFibrations_iff _).1 (hq j)).2).trans
      (compareComponents b j).symm
  let h : Bool ≃ PUnit := (π₀DiscreteKanEquiv Bool).symm.trans
    ((components WalkingSpan.left).symm.trans ((π₀Functor.mapIso e).toEquiv.trans
      ((components WalkingSpan.zero).trans (π₀DiscreteKanEquiv PUnit))))
  exact Bool.false_ne_true (h.injective (Subsingleton.elim (h false) (h true)))

end

end HigherToposTheory.Examples.OrdinaryCofibrantStrictification
