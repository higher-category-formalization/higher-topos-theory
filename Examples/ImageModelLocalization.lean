module

import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter3.EnrichedModel.ImageClassifierReflection
import HigherToposTheory.Chapter3.EnrichedModel.ImageModelLocalization
import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! # Comparing localized Homs across a universe lift -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace ImageModelLocalizationExamples

noncomputable section

attribute [local instance] trivialModelStructure

private abbrev lift : (Type) ⥤ (Type 1) := uliftFunctor.{1, 0}

private theorem liftWeakEquivalences :
    weakEquivalences (Type) ≤ (weakEquivalences (Type 1)).inverseImage lift := by
  intro X Y f hf
  let : IsIso f := (trivialModelStructure_weakEquivalence_iff (Type) f).1 ((weakEquivalence_iff _).2 hf)
  exact (weakEquivalence_iff _).1
    ((trivialModelStructure_weakEquivalence_iff (Type 1) (lift.map f)).2 inferInstance)

private theorem liftCofibrations :
    cofibrations (Type) ≤ (cofibrations (Type 1)).inverseImage lift :=
  fun _ _ f _ ↦ (cofibration_iff _).1 (trivialModelStructure_cofibration (Type 1) (lift.map f))

private theorem liftFibrations :
    fibrations (Type) ≤ (fibrations (Type 1)).inverseImage lift :=
  fun _ _ f _ ↦ (fibration_iff _).1 (trivialModelStructure_fibration (Type 1) (lift.map f))

private theorem lift_mk_bijective (X Y : Type) :
    Function.Bijective (fun f : localizedHom X Y ↦ (modelLocalizationComparison lift liftWeakEquivalences).map f) :=
  modelLocalizationComparison_map_bijective lift liftWeakEquivalences liftCofibrations liftFibrations
    fullyFaithfulULiftFunctor X Y

/-- The comparison keeps the two distinct points of a lifted Boolean type distinct. -/
example :
    let f : (PUnit : Type) ⟶ Bool := TypeCat.ofHom fun _ ↦ false
    let g : (PUnit : Type) ⟶ Bool := TypeCat.ofHom fun _ ↦ true
    let Q := (weakEquivalences (Type)).Q
    let L := modelLocalizationComparison lift liftWeakEquivalences
    L.map (Q.map f) ≠ L.map (Q.map g) := by
  intro f g Q L eq
  have hInverts : weakEquivalences (Type) ≤ isomorphisms (Type) :=
    fun _ _ a h ↦ (trivialModelStructure_weakEquivalence_iff (Type) a).1 ((weakEquivalence_iff _).2 h)
  let := Functor.IsLocalization.for_id (weakEquivalences (Type)) hInverts
  let : Q.Faithful := Functor.Faithful.of_iso
    (Localization.compUniqFunctor (𝟭 (Type)) Q (weakEquivalences (Type)))
  have h : f = g := Q.map_injective ((lift_mk_bijective PUnit Bool).1 eq)
  have he := congrArg (fun a : (PUnit : Type) ⟶ Bool ↦ a PUnit.unit) h
  cases he

section Classifier

attribute [local instance] enrichedCategory

local instance : (weakEquivalences (Type)).IsMonoidal := weakEquivalences_isMonoidal_trivial _
local instance : (weakEquivalences (Type 1)).IsMonoidal := weakEquivalences_isMonoidal_trivial _
local instance : lift.Monoidal := Functor.Monoidal.ofChosenFiniteProducts uliftFunctor.{1, 0}

private abbrev arrow : EnrichedCat.{0, 1, 0} (Type) := walkingArrow (𝟙_ (Type))
private abbrev classifier : arrow ⟶ walkingIsomorphism (Type) := walkingArrowToIsomorphism (Type)

private def originalIso :
    toHo (walkingIsomorphism (Type)) (classifier.obj WalkingArrow.Obj.source) ≅
      toHo (walkingIsomorphism (Type)) (classifier.obj WalkingArrow.Obj.target) := by
  let : IsIso (localizedClassifiedEdge classifier) := isIso_localizedClassifiedEdge_walkingArrowToIsomorphism
  exact asIso (localizedClassifiedEdge classifier)

/-- A prescribed inverse between distinct endpoints of the universe-lifted classifier
is reflected with its inverse map preserved. -/
example :
    let K := imageHomotopyComparison lift liftWeakEquivalences (walkingIsomorphism (Type))
    let targetIso := K.mapIso originalIso
    ∃ sourceIso : toHo (walkingIsomorphism (Type)) (classifier.obj WalkingArrow.Obj.source) ≅
        toHo (walkingIsomorphism (Type)) (classifier.obj WalkingArrow.Obj.target),
      sourceIso.hom = localizedClassifiedEdge classifier ∧ K.map sourceIso.inv = targetIso.inv ∧
        classifier.obj WalkingArrow.Obj.source ≠ classifier.obj WalkingArrow.Obj.target := by
  intro K targetIso
  have ht : targetIso.hom = localizedClassifiedEdge (liftLocalizationInterval.{0, 1} lift classifier) :=
    imageHomotopyComparison_map_classifiedEdge lift liftWeakEquivalences classifier
  obtain ⟨i, hi, hi'⟩ := exists_source_iso_of_imageClassifierIso lift liftWeakEquivalences
    lift_mk_bijective classifier targetIso ht
  refine ⟨i, hi, hi', ?_⟩
  intro h
  change WalkingIsomorphismObject.source = WalkingIsomorphismObject.target at h
  cases h

end Classifier

end

end ImageModelLocalizationExamples
