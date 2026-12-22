module

import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

/-!
# Simplicial sets as an excellent model category

The first example shows that the invertibility hypothesis of HTT Definition A.3.2.12
needs the condition on the morphism: adjoining a strict inverse to the universal arrow
changes the walking arrow. The second one uses the enriched model structure obtained from
the single statement that simplicial sets are excellent.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedModel
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

namespace SimplicialSetsExcellentExamples

attribute [local instance] enrichedCategory kanQuillenModelCategory
  isMonoidal_weakEquivalences_kan preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

private theorem isIso_walking :
    IsIso (homMk (C := walkingIsomorphism SSet.{0}) (x := WalkingIsomorphismObject.source)
      (y := WalkingIsomorphismObject.target) PUnit.unit) :=
  ⟨homMk (C := walkingIsomorphism SSet.{0}) (x := WalkingIsomorphismObject.target)
      (y := WalkingIsomorphismObject.source) PUnit.unit,
    (homMk_comp _ _).trans (homMk_id _), (homMk_comp _ _).trans (homMk_id _)⟩

private theorem walkingArrow_not_equivalence :
    ¬ enrichedWeakEquivalences SSet.{0} (walkingArrowToIsomorphism SSet.{0}) := by
  intro h
  let v : ((WalkingArrow.Obj.source : walkingArrow (𝟙_ SSet.{0})) ⟶[SSet.{0}]
    WalkingArrow.Obj.target) _⦋0⦌ := PUnit.unit
  have h₁ : IsEnrichedEquivalence (homotopyBase SSet.{0}) (SSet.const (X := 𝟙_ SSet.{0}) v) :=
    (isEnrichedEquivalence_map_iff (walkingArrowToIsomorphism SSet.{0}) h.1 _).1
      ((isEnrichedEquivalence_kan_iff _).2 isIso_walking)
  have h₂ : IsIso (homMk v) := (isEnrichedEquivalence_kan_iff v).1 h₁
  obtain ⟨w, -⟩ := homMk_surjective _ _ (inv (homMk v))
  exact ((initial.to ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})).app _ w).property.elim

/-- The identity of the walking arrow is a cofibration classifying a morphism that is not
an equivalence, and the conclusion of the invertibility hypothesis fails for it. -/
example : ∃ (P : EnrichedCat.{0, 1, 0} SSet.{0}) (h : walkingIsomorphism SSet.{0} ⟶ P)
    (j : walkingArrow (𝟙_ SSet.{0}) ⟶ P),
    enrichedCofibrations SSet.{0} (𝟙 (walkingArrow (𝟙_ SSet.{0}))) ∧
      IsPushout (walkingArrowToIsomorphism SSet.{0}) (𝟙 _) h j ∧
      ¬ enrichedWeakEquivalences SSet.{0} j :=
  ⟨_, 𝟙 _, walkingArrowToIsomorphism SSet.{0}, (enrichedCells SSet.{0}).rlp.llp.id_mem _,
    IsPushout.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩,
    walkingArrow_not_equivalence⟩

/-- In the enriched model structure the enriched arrow on `Δ¹` is not fibrant. -/
example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    ¬ IsFibrant (walkingArrow (Δ[1] : SSet.{0})) := fun h ↦
  not_kanComplex_stdSimplex_one
    (isExcellentModelCategory_kan.isLocallyFibrant_of_isFibrant _ h
      WalkingArrow.Obj.source WalkingArrow.Obj.target)

end SimplicialSetsExcellentExamples
