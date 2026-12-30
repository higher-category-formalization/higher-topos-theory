module

import HigherToposTheory

-- RestrictionQuillenEquivalence (HTT Proposition A.3.3.8)
example : List Lean.Name :=
  [``HigherToposTheory.RestrictionEquivalence.isQuillenEquivalence_projective,
    ``HigherToposTheory.RestrictionEquivalence.isQuillenEquivalence_injective,
    ``HigherToposTheory.RestrictionEquivalence.isQuillenEquivalence_projective_of_isCombinatorial,
    ``HigherToposTheory.RestrictionEquivalence.isQuillenEquivalence_injective_of_isCombinatorial,
    ``HigherToposTheory.RestrictionEquivalence.extensionLeft_weakEquivalenceCriterion,
    ``HigherToposTheory.RestrictionEquivalence.restriction_weakEquivalenceCriterion_injective,
    ``HigherToposTheory.RestrictionEquivalence.restrictionLocalization,
    ``HigherToposTheory.RestrictionEquivalence.restrictionLocalization_isEquivalence,
    ``HigherToposTheory.RestrictionEquivalence.extensionLeft_weakEquivalenceCriterion_of_hom,
    ``HigherToposTheory.RestrictionEquivalence.unit_mem_diagramWeakEquivalences,
    ``HigherToposTheory.RestrictionEquivalence.weakEquivalence_component_of_essSurj,
    ``HigherToposTheory.RestrictionEquivalence.restrictionCompIso,
    ``HigherToposTheory.RestrictionEquivalence.prodEnrichment,
    ``HigherToposTheory.IsQuillenAdjunction.weakEquivalenceCriterion_of_comp_right]
