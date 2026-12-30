module

public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
public import HigherToposTheory.Chapter4.SpacesLimitExistence
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms

/-!
# Čech nerves with prescribed augmentation edge

For the pointwise reduction of HTT 6.5.3.10, both in spaces and in presheaves,
use HTT 6.1.2.11 with the *given* edge on the degree-zero truncation.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.GroupoidResolution
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The opposite of the simplex category nerve is degreewise small. -/
instance smallSimplexCategoryNerveOp : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := by
  intro d
  let A := AsSmall.{u + 1} SimplexCategory
  let r : Aᵒᵖ ⥤ SimplexCategoryᵒᵖ := (AsSmall.down : A ⥤ SimplexCategory).op
  let s : SimplexCategoryᵒᵖ ⥤ Aᵒᵖ := (AsSmall.up : SimplexCategory ⥤ A).op
  let i := ((nerveOpIso A).app d)
  change Small.{u} ((nerve A).op.obj d)
  refine small_of_injective.{u} (β := ComposableArrows SimplexCategoryᵒᵖ d.unop.len)
    (f := fun z ↦ (i.inv z : ComposableArrows Aᵒᵖ d.unop.len) ⋙ r) ?_
  intro z z' hz
  have hsr := congrArg (fun t : ComposableArrows SimplexCategoryᵒᵖ d.unop.len ↦ t ⋙ s) hz
  have hi : i.inv z = i.inv z' := hsr
  simpa using congrArg i.hom hi

/-- Extend the specified edge to a Čech nerve using just the outgoing comma limits. -/
theorem exists_cechNerveOf_of_zeroTruncationLimits {C : SSet.{u}} [C.Quasicategory]
    (hC : HasZeroTruncationLimits C) {a b : C _⦋0⦌} (f : C.Edge a b) :
    ∃ Q : AugmentedSimplicialObjectIn C, IsCechNerveOf Q f := by
  let j := truncatedAugmentationEdgeMap.{u}
  have hj : j ≫ truncatedAugmentedSimplexInclusion 0 = augmentationEdgeMap :=
    Subcomplex.lift_ι _ _
  have : Mono (j ≫ truncatedAugmentedSimplexInclusion 0) := hj.symm ▸ mono_augmentationEdgeMap
  have : Mono j := mono_of_mono _ (truncatedAugmentedSimplexInclusion 0)
  let : Epi j := epi_truncatedAugmentationEdgeMap
  let : IsIso j := isIso_of_mono_of_epi j
  obtain ⟨Q, hQ, hCech⟩ := exists_cechNerve_of_zeroTruncationLimits hC
    (inv j ≫ SSet.yonedaEquiv.symm f.edge)
  refine ⟨Q, hCech, ?_⟩
  have he : j ≫ (truncatedAugmentedSimplexInclusion 0 ≫ Q) = SSet.yonedaEquiv.symm f.edge := by
    rw [hQ, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, hj, augmentationEdgeMap_comp] at he
  exact SSet.yonedaEquiv.symm.injective he

/-- Spaces admit the limits used by the degree-zero truncation of the augmented simplex category. -/
theorem spaces_hasZeroTruncationLimits : HasZeroTruncationLimits spaces.{u} :=
  hasZeroTruncationLimits_of_smallLimits fun K hK D ↦ by
    have : FunctorToTypes.Small.{u} K := fun d ↦ @small_lift.{u + 1, u, 0} _ (hK d)
    obtain ⟨q, hq, -, hlim⟩ := exists_limitDiagram_spaces D
    exact ⟨q, hq, hlim⟩

/-- Every morphism of spaces has a Čech nerve. -/
theorem exists_cechNerveOf_spaces {a b : spaces.{u} _⦋0⦌} (f : spaces.{u}.Edge a b) :
    ∃ Q : AugmentedSimplicialObjectIn spaces.{u}, IsCechNerveOf Q f :=
  exists_cechNerveOf_of_zeroTruncationLimits spaces_hasZeroTruncationLimits f

end

end HigherToposTheory
