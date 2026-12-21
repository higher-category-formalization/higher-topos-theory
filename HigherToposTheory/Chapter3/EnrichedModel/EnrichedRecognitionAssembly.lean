module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCocompleteness
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedPerfectness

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

noncomputable abbrev sourceCofibrationGenerators :=
  ofHoms (enrichedGenerator.{w,w,u} A B i)

/-- Apply the model recognition criterion to the specified generating
cofibrations and original enriched weak equivalences. -/
theorem recognize_of_accessible_and_walkingPushout
    (allCofibrant : ∀ X : V, IsCofibrant X)
    (hgen : weakSaturation.{w} (ofHoms i) = cofibrations V)
    (haccessible : IsAccessibleSubcategory.{w}
      (fun A : Arrow (EnrichedCat.{w,u,w} V) => enrichedWeakEquivalences V A.hom))
    (hwalk : ∀ j, preservesWeakEquivalencesAfterPushout (enrichedWeakEquivalences.{w,w,u} V)
      (walkingArrowMap (i j))) :
    ∃ M : ModelCategory (EnrichedCat.{w,u,w} V), letI := M
      IsLeftProper (EnrichedCat.{w,u,w} V) ∧
      cofibrations _ = weakSaturation.{w} (sourceCofibrationGenerators i) ∧
      weakEquivalences _ = enrichedWeakEquivalences V ∧
      fibrations _ = (weakSaturation.{w} (sourceCofibrationGenerators i) ⊓
        enrichedWeakEquivalences V).rlp ∧
      ∃ (J' : MorphismProperty (EnrichedCat.{w,u,w} V)) (_ : IsSmall.{w} J'),
        trivialCofibrations _ = weakSaturation.{w} J' := by
  have := EnrichedCocompleteness.locallyPresentable (V := V)
  have := enrichedGenerators_small.{w,w,u,w} A B i
  have hp := (enrichedPerfectness_iff_accessible allCofibrant).mpr haccessible
  have hpush : sourceCofibrationGenerators i ≤
      preservesWeakEquivalencesAfterPushout (enrichedWeakEquivalences V) := by
    intro X Y f hf
    obtain ⟨(_ | j)⟩ := hf
    · exact EnrichedCoproducts.addObject_preservesWeakEquivalencesAfterPushout
    · exact hwalk j
  exact exists_leftProper_combinatorialModelCategory_of_perfect _ _ hp hpush
    (generators_rlp_le_enrichedWeakEquivalences A B i hgen)

end HigherToposTheory.EnrichedModel
