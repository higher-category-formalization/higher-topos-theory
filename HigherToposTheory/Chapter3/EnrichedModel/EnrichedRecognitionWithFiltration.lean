module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentWeakEquivalence
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedRecognitionAssembly

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory

namespace HigherToposTheory.EnrichedModel

universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [HasColimitsOfSize.{w,w} V] [IsLocallyPresentable.{w} V]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]
  {J : Type w} {A B : J → V} (i : ∀ j, A j ⟶ B j)

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorLeft K) :=
  preservesSmallestColimits_of_preservesColimits (tensorLeft K)

/-- Recognition for the source model once the full enriched weak-equivalence
arrow class is accessible. The walking-arrow premise uses the actual hom filtration. -/
theorem recognize_of_accessible
    (allCofibrant : ∀ X : V, IsCofibrant X)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom → Cofibration (P □ Q).hom)
    (hgen : weakSaturation.{w} (ofHoms i) = cofibrations V)
    (haccessible : IsAccessibleSubcategory.{w}
      (fun A : Arrow (EnrichedCat.{w,u,w} V) => enrichedWeakEquivalences V A.hom)) :
    ∃ M : ModelCategory (EnrichedCat.{w,u,w} V), letI := M
      IsLeftProper (EnrichedCat.{w,u,w} V) ∧
      cofibrations _ = weakSaturation.{w} (sourceCofibrationGenerators i) ∧
      weakEquivalences _ = enrichedWeakEquivalences V ∧
      fibrations _ = (weakSaturation.{w} (sourceCofibrationGenerators i) ⊓
        enrichedWeakEquivalences V).rlp ∧
      ∃ (J' : MorphismProperty (EnrichedCat.{w,u,w} V)) (_ : IsSmall.{w} J'),
        trivialCofibrations _ = weakSaturation.{w} J' := by
  apply recognize_of_accessible_and_walkingPushout i allCofibrant hgen haccessible
  intro j
  have : Cofibration (i j) := (cofibration_iff _).mpr (by
    rw [← hgen]
    exact le_weakSaturation _ _ ⟨j⟩)
  exact WalkingRightModule.walkingArrow_preservesWeakEquivalencesAfterPushout
    (i j) allCofibrant productCof

end HigherToposTheory.EnrichedModel
