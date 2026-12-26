module

public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLift
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedDiagramTensorCofibrations

/-!
# Enriched cofibrations after enlarging the base

The two types of generating cells for HTT Proposition A.3.2.4 map to the
corresponding cells of the enlarged base. The arrow isomorphisms use the
original endpoints and the monoidal unit and initial-object comparisons.
The weak saturation argument then applies to the cofibrations of the
actual excellent enriched models.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open Functor.LaxMonoidal

universe w v u u'

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S']
  (J : S ⥤ S') [J.Monoidal]

/-- The image of the add-object cell is the add-object cell of the enlarged base. -/
def changeBaseLift_addObject_arrowIso :
    Arrow.mk (addObject S') ≅ Arrow.mk ((changeBaseLift.{w, v} J).map (addObject S)) := by
  let l : empty S' ⟶ (changeBaseLift.{w, v} J).obj (empty S) := fromEmpty S' _
  let r : point S' ⟶ (changeBaseLift.{w, v} J).obj (point S) :=
    selectObject S' (ULift.up PUnit.unit)
  have : IsIso l := isIso_of_bijective_of_hom_isIso l
    ⟨fun x ↦ PEmpty.elim x, fun x ↦ PEmpty.elim x.down⟩ (fun x ↦ PEmpty.elim x)
  have : IsIso r := isIso_of_bijective_of_hom_isIso r
    ⟨fun ⟨⟩ ⟨⟩ _ ↦ rfl, fun ⟨⟨⟩⟩ ↦ ⟨PUnit.unit, rfl⟩⟩ fun _ _ ↦ by
      change IsIso (ε J ≫ J.map (𝟙 (𝟙_ S)))
      rw [J.map_id, Category.comp_id]
      infer_instance
  exact Arrow.isoMk (asIso l) (asIso r) (EnrichedFunctor.ext S'
    (fun x ↦ PEmpty.elim x) (fun x ↦ PEmpty.elim x))

section WalkingArrow

variable [HasInitial S] [HasInitial S']
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [PreservesColimit (Functor.empty.{0} S) J]

/-- The raised walking arrow of `X` is obtained from the walking arrow of `J.obj X`
by the comparison classifying the identity of `J.obj X`. -/
def changeBaseLift_walkingArrowIso (X : S) :
    walkingArrow (J.obj X) ≅ (changeBaseLift.{w, v} J).obj (walkingArrow X) := by
  let hom : walkingArrow (J.obj X) ⟶ (changeBaseLift.{w, v} J).obj (walkingArrow X) :=
    WalkingArrow.desc (J.obj X)
      (ULift.up WalkingArrow.Obj.source) (ULift.up WalkingArrow.Obj.target) (𝟙 (J.obj X))
  let lower : (changeBaseLift.{w, v} J).obj (walkingArrow X) → walkingArrow (J.obj X)
    | ⟨.source⟩ => .source
    | ⟨.target⟩ => .target
  have hinj : Function.LeftInverse lower hom.obj := by
    rintro (_ | _) <;> rfl
  have hsurj : Function.RightInverse lower hom.obj := by
    rintro ⟨(_ | _)⟩ <;> rfl
  have hInit : IsInitial (J.obj (⊥_ S)) := initialIsInitial.isInitialObj J _
  have : IsIso hom := isIso_of_bijective_of_hom_isIso hom
    ⟨hinj.injective, hsurj.surjective⟩ fun x y ↦ by
        cases x <;> cases y
        · change IsIso (ε J ≫ J.map (𝟙 (𝟙_ S)))
          rw [J.map_id, Category.comp_id]
          infer_instance
        · change IsIso (𝟙 (J.obj X))
          infer_instance
        · change IsIso (initial.to (J.obj (⊥_ S)))
          have heq : initial.to (J.obj (⊥_ S)) = (initialIsInitial.uniqueUpToIso hInit).hom :=
            initialIsInitial.hom_ext _ _
          rw [heq]
          infer_instance
        · change IsIso (ε J ≫ J.map (𝟙 (𝟙_ S)))
          rw [J.map_id, Category.comp_id]
          infer_instance
  exact asIso hom

/-- The walking-arrow comparison commutes with the original map on the forward Hom. -/
def changeBaseLift_walkingArrowMap_arrowIso {X Y : S} (f : X ⟶ Y) :
    Arrow.mk (walkingArrowMap (J.map f)) ≅
      Arrow.mk ((changeBaseLift.{w, v} J).map (walkingArrowMap f)) := by
  refine Arrow.isoMk (changeBaseLift_walkingArrowIso J X)
    (changeBaseLift_walkingArrowIso J Y) (WalkingArrow.ext (J.obj X) rfl rfl ?_)
  change (𝟙 (J.obj X) ≫ J.map f) ≫ 𝟙 _ = J.map f ≫ 𝟙 (J.obj Y)
  rw [Category.id_comp]

end WalkingArrow

section Cofibrations

variable [ModelCategory S] [ModelCategory S']
  [PreservesColimitsOfSize.{w, w} J] [IsLocallyPresentable.{w} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X)]

/-- An old-small-colimit-preserving strong monoidal base change sends enriched
cofibrations to enriched cofibrations when it sends base cofibrations to base
cofibrations. The source uses any small set of generating base cofibrations. -/
theorem enrichedCofibrations_changeBaseLift [HasInitial S] [HasInitial S']
    {I : Type w} {A B : I → S} (i : ∀ k, A k ⟶ B k)
    (hI : weakSaturation.{w} (ofHoms i) = cofibrations S)
    (hJ : ∀ {X Y : S} (f : X ⟶ Y), Cofibration f → Cofibration (J.map f))
    {C D : EnrichedCat.{w, u, w} S} {f : C ⟶ D} (hf : enrichedCofibrations S f) :
    enrichedCofibrations S' ((changeBaseLift.{w, v} J).map f) := by
  let L := changeBaseLift.{w, v} J
  let : PreservesColimitsOfSize.{w, w} L := preservesColimitsOfSize_changeBaseLift J
  let : IsWeaklySaturated.{w} (enrichedCofibrations S') := by
    change IsWeaklySaturated.{w} (enrichedCells S').rlp.llp
    infer_instance
  let : (enrichedCofibrations S').RespectsIso := by
    change (enrichedCells S').rlp.llp.RespectsIso
    infer_instance
  let : IsWeaklySaturated.{w} ((enrichedCofibrations S').inverseImage L) :=
    isWeaklySaturated_inverseImage_of_preservesColimits L _
  let : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  rw [← weakSaturation_eq_enrichedCofibrations i hI] at hf
  refine weakSaturation_le (W := (enrichedCofibrations S').inverseImage L) ?_ f hf
  rintro _ _ _ ⟨k⟩
  cases k with
  | none =>
    change enrichedCofibrations S' (L.map (addObject S))
    rw [← (enrichedCofibrations S').arrow_mk_iso_iff (changeBaseLift_addObject_arrowIso J)]
    exact fun _ _ p hp ↦ hp _ .object
  | some k =>
    change enrichedCofibrations S' (L.map (walkingArrowMap (i k)))
    rw [← (enrichedCofibrations S').arrow_mk_iso_iff (changeBaseLift_walkingArrowMap_arrowIso J (i k))]
    have hi : Cofibration (i k) :=
      (cofibration_iff _).2 (hI ▸ le_weakSaturation (ofHoms i) _ ⟨k⟩)
    exact fun _ _ p hp ↦ hp _ (.hom _ (hJ _ hi))

end Cofibrations

section Excellent

variable [ModelCategory S] [ModelCategory S'] [SymmetricCategory S] [SymmetricCategory S']
  [(weakEquivalences S).IsMonoidal] [(weakEquivalences S').IsMonoidal]
  [HasInitial S] [HasInitial S'] [PreservesColimitsOfSize.{w, w} J]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]

/-- Preservation of cofibrations for the actual enriched model structures of
the two excellent bases. -/
theorem IsExcellentModelCategory.cofibration_changeBaseLift
    (hS : IsExcellentModelCategory S) (hS' : IsExcellentModelCategory S')
    (hJ : ∀ {X Y : S} (f : X ⟶ Y), Cofibration f → Cofibration (J.map f))
    {C D : EnrichedCat.{w, u, w} S} (f : C ⟶ D) :
    letI := hS.enrichedModel
    letI := hS'.enrichedModel
    Cofibration f → Cofibration ((changeBaseLift.{w, v} J).map f) := by
  let := hS.enrichedModel
  let := hS'.enrichedModel
  let := hS.isLocallyPresentable
  let := hS.preservesColimits_tensorLeft
  let := hS.preservesColimits_tensorRight
  obtain ⟨I, A, B, i, T, hT, hI, _, _, _⟩ := hS.exists_generators
  simp only [cofibration_iff, hS.enrichedModel_cofibrations, hS'.enrichedModel_cofibrations]
  exact enrichedCofibrations_changeBaseLift J i hI hJ

end Excellent

end

end HigherToposTheory.EnrichedModel
