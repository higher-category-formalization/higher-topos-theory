module

public import HigherToposTheory.Chapter1.EnrichedDiagramFree
public import HigherToposTheory.Chapter1.EnrichedDiagramLimits
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Conical limits and colimits from tensors and cotensors

Tensors and cotensors give the preservation hypotheses for the pointwise
limit and colimit constructions in the category of enriched functors.
-/

@[expose] public section

open CategoryTheory Limits

universe u v a h c j k

namespace HigherToposTheory

noncomputable section

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory V D]
  {C : Type c} [EnrichedCategory V C] {J : Type j} [Category.{k} J]

/-- Tensors ensure each ordinary limit is conical in the enrichment. -/
theorem EnrichedTensors.hasConicalLimit (T : EnrichedTensors V D)
    (F : J ⥤ D) [HasLimit F] : Enriched.HasConicalLimit V F where
  preservesLimit_eCoyoneda X := by
    let := (T.tensorParameterAdjunction X).isRightAdjoint
    infer_instance

/-- Cotensors ensure the contravariant enriched representables send colimits to limits. -/
theorem EnrichedCotensors.preservesLimit_op (R : EnrichedCotensors V D)
    (F : J ⥤ D) (B : D) : PreservesLimit F.op ((eHomFunctor V D).flip.obj B) := by
  let := (R.cotensorParameterAdjunction B).isRightAdjoint
  infer_instance

/-- Enriched functor categories admit the available conical limits of the target. -/
theorem EnrichedTensors.enrichedFunctor_hasLimitsOfShape (T : EnrichedTensors V D)
    [BraidedCategory V] [HasLimitsOfShape J D] :
    HasLimitsOfShape J (EnrichedFunctorCategory V C D) := by
  let : Enriched.HasConicalLimitsOfShape J V D := ⟨fun F ↦ T.hasConicalLimit F⟩
  exact EnrichedFunctorCategory.hasLimitsOfShape_of_hasConicalLimits

/-- Enriched functor categories admit the available conical colimits of the target. -/
theorem EnrichedCotensors.enrichedFunctor_hasColimitsOfShape (R : EnrichedCotensors V D)
    [BraidedCategory V] [HasColimitsOfShape J D] :
    HasColimitsOfShape J (EnrichedFunctorCategory V C D) := by
  let (F : J ⥤ D) (B : D) := R.preservesLimit_op F B
  exact EnrichedFunctorCategory.hasColimitsOfShape_of_preservesLimit_op

/-- Evaluation preserves those enriched functor colimits. -/
theorem EnrichedCotensors.evaluation_preservesColimitsOfShape (R : EnrichedCotensors V D)
    [BraidedCategory V] [HasColimitsOfShape J D] (x : C) :
    PreservesColimitsOfShape J (EnrichedFunctorCategory.evaluation (V := V) (A := D) x) := by
  let (F : J ⥤ D) (B : D) := R.preservesLimit_op F B
  exact EnrichedFunctorCategory.evaluation_preservesColimitsOfShape x

end

end HigherToposTheory
