module

import HigherToposTheory

open HigherToposTheory

-- HTT Lemma 6.5.3.9 and the adapter to Definition 6.5.3.2
example : List Lean.Name := [
  ``IsInfinityTopos.isEffectiveHypercovering_of_isCoskeletal,
  ``CoskeletalHypercoverEffectivity.isHypercover_iff_isHypercovering,
  ``CoskeletalHypercoverEffectivity.exists_finalGeometricRealization,
  ``CoskeletalHypercoverEffectivity.exists_finalGeometricRealization_of_isInfinityTopos,
  ``CoskeletalHypercoverEffectivity.exists_finalGeometricRealization_of_universalColimits,
  ``CoskeletalHypercoverEffectivity.exists_finalGeometricRealization_of_coskeletal_hypercover]
