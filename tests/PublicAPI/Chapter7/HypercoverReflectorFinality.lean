module

import HigherToposTheory

open HigherToposTheory.HypercoverFiniteRefinement

example : List Lean.Name :=
  [``existsUnique_representableSliceMappingTest, ``representableSliceReflectorUnitComparison,
    ``isIso_representableSliceReflectorUnitComparison,
    ``representableSliceMappingTest_restrict_readback, ``representableSliceReflectorUnitComparison_unit_square,
    ``isIso_reflected_representableBaseChangeAugmentation,
    ``completedPresheafEdge, ``completedPresheafFunctor, ``completedRepresentableSliceRestriction_augmentation,
    ``completedHypercoverPresheaf_restrict, ``completedPresheafEdge_restrict,
    ``completedRepresentableSliceRestriction_coherent, ``completedRepresentableSliceRestrictionSourceIso,
    ``completedRepresentableSliceRestrictionTargetIso, ``representableSliceMappingTest_restrict_mate,
    ``completedRepresentableSliceRestrictionSourceIso_naturality,
    ``representableSliceMappingTest_refinement, ``representableSliceMappingTest_restrict_refinement,
    ``completedRepresentableSliceRestrictionCompIso, ``completedRepresentableSliceRestrictionSourceIso_comp,
    ``completedRepresentableSliceRestrictionTargetIso_comp, ``representableSliceMappingTest_restrict_comp,
    ``representableSliceRestriction_comp, ``representableSliceCoefficient_comp, ``representableSliceUnit_comp,
    ``representableSliceMappingTest_restrict_comp_coefficient,
    ``completedHypercoverPresheaf, ``completedHypercoverAugmentation,
    ``isFinal_completedHypercoverPresheaf, ``isIso_completedHypercoverAugmentation,
    ``projectedHypercoversAreFinal, ``representableSliceSection, ``representableSliceSection_app,
    ``representableSliceAugmentation, ``isPullback_representableSliceAugmentation,
    ``strictLocalAcyclic_representableSliceAugmentation, ``reflected_representableSliceAugmentation,
    ``representableBaseChangeAugmentation, ``strictLocalAcyclic_representableBaseChangeAugmentation,
    ``representableSliceRestrictionTargetIso, ``representableSliceRestrictionIso,
    ``representableSliceRestrictionIso_hom_fst, ``representableSliceRestrictionIso_hom_snd,
    ``representableSliceAugmentationMap, ``representableSliceAugmentationMap_fst,
    ``representableSliceAugmentationMap_snd, ``representableBaseChangeAugmentationMap,
    ``representableBaseChangeAugmentationMap_fst, ``representableBaseChangeAugmentationMap_snd,
    ``representableSliceRestrictionIso_naturality, ``representableSliceRestrictionIso_comp,
    ``representableBaseChangeAugmentationCompIso, ``representableBaseChangeAugmentationCompIso_hom_fst,
    ``representableBaseChangeAugmentationCompIso_hom_snd, ``representableSliceRestrictionCompIso,
    ``strictLocalAcyclic_restrictRepresentableSliceAugmentation]
