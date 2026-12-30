module

import HigherToposTheory.Chapter4.HomotopyCategoryCounterexample

/-! Downstream access to the counterexample to HTT Remark 1.1.3.8 from its module alone. -/

open CategoryTheory HigherToposTheory

/-- The relation unfolds to chains of functors which induce equivalences of H-enriched homotopy
categories. -/
example (C D : TopologicalCategory.{0, 0}) :
    TopologicalCategory.AreEquivalent C D ↔ Relation.EqvGen (fun C D : TopologicalCategory.{0, 0} ↦
      ∃ F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{0} C D,
        LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
          (geometricHomotopyFunctor F)) C D :=
  Iff.rfl

/-- The hom object of the simplicial category of a crossed module is the simplicial group. -/
example (K : AbelianCrossedModule.{0}) (x y : K.Delooping) :
    (x ⟶[SSet.{0}] y) = K.simplicialGroup :=
  rfl

/-- The coherent nerves of the two crossed modules are found to be quasicategories. -/
example (K : AbelianCrossedModule.{0}) : K.coherentNerve.Quasicategory := inferInstance

example : List Lean.Name := [
  ``AreEnrichedEquivalent.refl,
  ``AreEnrichedEquivalent.symm,
  ``AreEnrichedEquivalent.trans,
  ``TopologicalCategory.AreEquivalent.homotopyEnrichment,
  ``SimplicialFunctor.AreEquivalent.realization,
  ``SimplicialMap.AreEquivalent.coherentRealization,
  ``AbelianCrossedModule.kanComplex_simplicialGroup,
  ``AbelianCrossedModule.homotopyOfGauge,
  ``AbelianCrossedModule.homMk_eq_iff,
  ``AbelianCrossedModule.exists_isInvolutionSimplex,
  ``AbelianCrossedModule.exists_boundary_of_isInvolutionSimplex,
  ``AbelianCrossedModule.exists_nontrivial_fixed_of_faithful,
  ``AbelianCrossedModule.splitToTwistedHomotopyFunctor_isEquivalence,
  ``TopologicalCategory.exists_homotopyEnrichment_equivalent_not_areEquivalent,
  ``SimplicialFunctor.exists_homotopyEnrichment_equivalent_not_areEquivalent,
  ``SimplicialMap.exists_homotopyEnrichment_equivalent_not_areEquivalent]
