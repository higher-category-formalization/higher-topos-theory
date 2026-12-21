module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCancellation
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedRecognitionProgress
public import HigherToposTheory.Chapter1.AccessibleSubcategories

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory

namespace HigherToposTheory.EnrichedModel
universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [HasColimitsOfSize.{w,w} V]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]

omit [HasColimitsOfSize.{w,w} V]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}] in
theorem enrichedWeakEquivalences_twoOutOfThree (allCofibrant : ∀ X : V, IsCofibrant X) :
    (enrichedWeakEquivalences.{w,w,u} V).HasTwoOutOfThreeProperty where
  toIsStableUnderComposition := inferInstance
  of_postcomp f g := enrichedWeakEquivalence_cancel_g f g
  of_precomp f g := enrichedWeakEquivalence_cancel_f f g allCofibrant

/-- The remaining perfectness requirement is accessibility of the full
subcategory of actual enriched weak-equivalence arrows. -/
theorem enrichedPerfectness_iff_accessible (allCofibrant : ∀ X : V, IsCofibrant X) :
    IsPerfectMorphismClass.{w} (enrichedWeakEquivalences.{w,w,u} V) ↔
      IsAccessibleSubcategory.{w}
        (fun A : Arrow (EnrichedCat.{w,u,w} V) => enrichedWeakEquivalences V A.hom) := by
  constructor
  · intro h
    let : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
    refine ⟨Cardinal.aleph0, inferInstance, (isKappaAccessibleSubcategory_iff_posets _ _).2
      ⟨?_, ?_⟩⟩
    · intro J _ _
      let : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0
      exact ⟨fun _ ⟨p⟩ => h.filteredColimits p.isColimit p.prop_diag_obj⟩
    · obtain ⟨Q, hQ, hW, hGen⟩ := h.smallGenerator
      refine ⟨Q, hQ, hW, fun A hA => ?_⟩
      obtain ⟨J, hJ, hFiltered, hA⟩ := hGen A hA
      exact ⟨J, hJ, (isCardinalFiltered_aleph0_iff J).2 hFiltered, hA⟩
  · rintro ⟨κ, _, hκ⟩
    refine ⟨enrichedWeakEquivalences_containsIsomorphisms,
      enrichedWeakEquivalences_twoOutOfThree allCofibrant,
      fun hc h => enrichedWeakEquivalences_arrowColimit hc h, ?_⟩
    obtain ⟨Q, hQ, hW, hGen⟩ := ((isKappaAccessibleSubcategory_iff_posets _ _).1 hκ).2
    refine ⟨Q, hQ, hW, fun A hA => ?_⟩
    obtain ⟨J, hJ, hFiltered, hA⟩ := hGen A hA
    exact ⟨J, hJ, isFiltered_of_isCardinalFiltered J κ, hA⟩

end HigherToposTheory.EnrichedModel
