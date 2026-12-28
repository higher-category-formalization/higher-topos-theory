module

import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedHomSlice
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter5.YonedaValueUniverse

/-! Factor the existing completed pairing through its actual Kan labels. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison HypercoverIndex HypercoverExInfinity
  EnrichedFunctorCategory NativeCoherentOpposite LocalModelStructure

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] diagramSimplicialEnrichment

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

variable (C : Type u) [SmallCategory C]

private abbrev CompletedPair := SimplicialCategoryProduct.obj (NativeCoherentOpposite.O (R C)) (R C)

private abbrev completedStrictHomFunctor :=
  coherentTwoVariableHom (R C) (fun x y ↦ raisedCompletedPresheaves_kan C y.unop x.unop)

private def completedPairValue (x : CompletedPair C) : simplicialEnrichmentULift.{u, u + 1} KanCat.{u} :=
  ⟨(show CompletedPresheaves C from x.2.unop) ⟶[SSet.{u}] (show CompletedPresheaves C from x.1.unop.unop),
    kan_hom (D := Cᵒᵖ ⥤ SSet.{u}) x.2.unop x.1.unop.unop⟩

private theorem completedPairValue_map_isIso (x y : CompletedPair C) :
    IsIso (rawKanLift.{u}.map (completedPairValue C x) (completedPairValue C y)) :=
  isIso_simplicialULiftExpComparison _ _

private def completedPairLabelMap (x y : CompletedPair C) :
    (x ⟶[SSet.{u + 1}] y) ⟶
      (completedPairValue C x ⟶[SSet.{u + 1}] completedPairValue C y) :=
  let : IsIso (rawKanLift.{u}.map (completedPairValue C x) (completedPairValue C y)) :=
    completedPairValue_map_isIso C x y
  (completedStrictHomFunctor C).map x y ≫ inv (rawKanLift.{u}.map (completedPairValue C x) (completedPairValue C y))

@[reassoc]
private theorem completedPairLabelMap_raw (x y : CompletedPair C) :
    completedPairLabelMap C x y ≫ rawKanLift.{u}.map (completedPairValue C x) (completedPairValue C y) =
      (completedStrictHomFunctor C).map x y := by
  let : IsIso (rawKanLift.{u}.map (completedPairValue C x) (completedPairValue C y)) :=
    completedPairValue_map_isIso C x y
  unfold completedPairLabelMap
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 550000 in
/-- The original two-variable completed Hom factors through its smaller Kan
values and the existing raw value lift, on the whole enriched chart. -/
private def completedPairKanLabels :
    EnrichedFunctor SSet.{u + 1} (CompletedPair C) (simplicialEnrichmentULift.{u, u + 1} KanCat.{u}) where
  obj := completedPairValue C
  map := completedPairLabelMap C
  map_id x := by
    let : IsIso (rawKanLift.{u}.map (completedPairValue C x) (completedPairValue C x)) :=
      completedPairValue_map_isIso C x x
    apply (cancel_mono (rawKanLift.{u}.map (completedPairValue C x) (completedPairValue C x))).1
    rw [Category.assoc, completedPairLabelMap_raw, rawKanLift.map_id, (completedStrictHomFunctor C).map_id]
    rfl
  map_comp x y z := by
    let : IsIso (rawKanLift.{u}.map (completedPairValue C x) (completedPairValue C z)) :=
      completedPairValue_map_isIso C x z
    apply (cancel_mono (rawKanLift.{u}.map (completedPairValue C x) (completedPairValue C z))).1
    rw [Category.assoc, completedPairLabelMap_raw, Category.assoc, rawKanLift.map_comp,
      ← Category.assoc, tensorHom_comp_tensorHom, completedPairLabelMap_raw, completedPairLabelMap_raw,
      (completedStrictHomFunctor C).map_comp]
    rfl

private theorem completedPairKanLabels_raw :
    (completedPairKanLabels C).comp SSet.{u + 1} rawKanLift.{u} = completedStrictHomFunctor C := by
  refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun x y ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  exact completedPairLabelMap_raw C x y

end

end HigherToposTheory.HoyoisTestSpaceNaturality
