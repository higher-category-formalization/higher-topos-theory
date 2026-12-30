module

import HigherToposTheory.Chapter4.CoherentDiagramFactorization
import HigherToposTheory.Chapter4.CoherentDiagramWeakEquivalence
import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import Mathlib.AlgebraicTopology.ModelCategory.Instances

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

/-- Factoring the same varying selection in the other order recovers its
actual endpoint, with a trivial fibration as the right factor. -/
theorem selectedPoint_survives_cofibration_factorization (b : Bool) :
    ∃ (M : EnrichedFunctorCategory SSet.{0} (coherentRealization.obj (nerve WalkingSpan)) SSet.{0})
      (i : _ ⟶ M) (p : M ⟶ _),
      (∀ x, Cofibration (component i x)) ∧
      (∀ x, trivialFibrations SSet.{0} (component p x)) ∧
      i ≫ p = selectedDiagramMap b ∧
      HEq (component (i ≫ p) (realizedVertex .left)) (leg b) := by
  obtain ⟨M, i, p, h, hi, hp⟩ :=
    HigherToposTheory.CoherentDiagramFactorization.exists_cofibration_trivialFibration
      (selectedDiagramMap b) sm7
  refine ⟨M, i, p, hi, hp, h, ?_⟩
  simpa only [h, (replacement b).fac] using selectedPoint_survives_factorization b


private def flipPoints : Two ≅ Two :=
  NatIso.ofComponents (fun _ ↦ (Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not).toIso)
    (fun _ ↦ rfl)

private def switch (b : Bool) : target b ≅ target (!b) :=
  spanIsoMk (Iso.refl Point) flipPoints (Iso.refl Point)
    (by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro t
      rfl)
    (by simp)

private def movingDiagram (b : Bool) :=
  (restriction SSet.{0} augmentation).obj
    (EnrichedFunctorCategory.of (DiscreteIndex.enrich (target b)))

private theorem diagram_isFibrant (b : Bool) (x : coherentRealization.obj (nerve WalkingSpan)) :
    IsFibrant ((movingDiagram b).toEnrichedFunctor.obj x) := by
  change IsFibrant ((target b).obj (augmentation.obj x))
  cases augmentation.obj x with
  | none => exact (inferInstance : IsFibrant Point)
  | some j =>
    cases j
    · exact (inferInstance : IsFibrant Two)
    · exact (inferInstance : IsFibrant Point)

private def movingSpan (b : Bool) :
    HigherToposTheory.CoherentDiagramFactorization.CofibrantSpan
      (movingDiagram b) (movingDiagram (!b)) := by
  let g := (restriction SSet.{0} augmentation).map (DiscreteIndex.enrichTransformation (switch b).hom)
  refine ⟨movingDiagram b, 𝟙 _, g, ?_, ?_, ?_⟩
  · intro x
    exact (SSet.modelCategoryQuillen.cofibration_iff _).2 (by infer_instance)
  · intro x
    rw [component_id]
    infer_instance
  · intro x
    dsimp only [g]
    erw [restriction_map_component, DiscreteIndex.enrichTransformation_component]
    let ev := (CategoryTheory.evaluation WalkingSpan SSet.{0}).obj (augmentation.obj x)
    have := Functor.map_isIso ev (switch b).hom
    change WeakEquivalence (ev.map (switch b).hom)
    exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{0}).of_isIso _)

/-- The walking spans with opposite point selections admit a span with a
bifibrant apex, and the two original selections differ on the left leg. -/
theorem switch_has_bifibrant_span (b : Bool) :
    (∃ S : HigherToposTheory.CoherentDiagramFactorization.CofibrantSpan
      (movingDiagram b) (movingDiagram (!b)),
      ∀ x, IsFibrant (S.apex.toEnrichedFunctor.obj x)) ∧ leg b ≠ leg (!b) := by
  refine ⟨(movingSpan b).exists_pointwiseBifibrant kanEnrichedTensors sm7
    (diagram_isFibrant b) (diagram_isFibrant (!b)), ?_⟩
  intro h
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app h (Opposite.op (SimplexCategory.mk 0))) PUnit.unit
  change b = !b at he
  cases b <;> contradiction


open HigherToposTheory.CoherentDiagramWeakEquivalence
open HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

private theorem diagram_selected (b : Bool) : Selected (movingDiagram b) :=
  fun x ↦ ⟨(underlyingModel_isCofibrant_iff SSet.{0} _).2 ((movingSpan b).cofibrant_apex x),
    (underlyingModel_isFibrant_iff SSet.{0} _).2 (diagram_isFibrant b x)⟩

private abbrev coherentSpanNerve := ObjectPresentation.nerve (coherentRealization.obj (nerve WalkingSpan))

/-- The two walking spans with opposite selections give homotopic diagrams
in the bifibrant nerve. Their point selections on the original left leg
are distinct. -/
theorem switch_is_homotopic (b : Bool) :
    AreHomotopic
      (diagram (𝟙 coherentSpanNerve) (movingDiagram b) (diagram_selected b))
      (diagram (𝟙 coherentSpanNerve) (movingDiagram (!b)) (diagram_selected (!b))) ∧
      leg b ≠ leg (!b) := by
  have hM : IsSimplicialModelCategory.{0} SSet.{0} := by
    apply (isEnrichedModelCategory_iff_isSimplicialModelCategory).1
    let := kanQuillen_isMonoidalModelCategory.{0}
    exact (isEnrichedModelCategory_iff_exists).2
      ⟨⟨kanEnrichedCotensors⟩, kanEnrichedTensors, kanEnrichedTensors_isModelCompatible⟩
  refine ⟨CoherentDiagramWeakEquivalence.areHomotopic _ hM (diagram_selected b) (diagram_selected (!b))
    (movingSpan b).right (movingSpan b).weak_right, (switch_has_bifibrant_span b).2⟩

end

end HigherToposTheory.Examples.CoherentDiagramFactorization
