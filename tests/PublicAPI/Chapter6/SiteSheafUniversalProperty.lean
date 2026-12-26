module

import HigherToposTheory

open HigherToposTheory

-- SiteSheafUniversalProperty (HTT Proposition 6.2.3.20)
example : List Lean.Name := [
  ``SiteSheafUniversalProperty.hasColimitDescent,
  ``SiteSheafUniversalProperty.giraud,
  ``SiteSheafUniversalProperty.sheaves,
  ``SiteSheafUniversalProperty.sheavesIso,
  ``SiteSheafUniversalProperty.exists_isQuasicategoryLeftAdjoint,
  ``SiteSheafUniversalProperty.isLeftExact_of_isQuasicategoryLeftAdjoint,
  ``SiteSheafUniversalProperty.isInfinityTopos_sheaves,
  ``SiteSheafUniversalProperty.exists_factorization_iff,
  ``SiteSheafUniversalProperty.CoveringCondition,
  ``SiteSheafUniversalProperty.CoveringCondition.of_areHomotopic,
  ``SiteSheafUniversalProperty.forall_isEffectiveEpimorphism_iff_coveringCondition,
  ``SiteSheafUniversalProperty.isFullyFaithful_sheafYonedaRestriction_sheaves,
  ``SiteSheafUniversalProperty.mem_essImage_sheafYonedaRestriction_sheaves_iff,
  ``SiteSheafUniversalProperty.sheafYonedaRestriction_universalProperty,
  ``SiteSheafUniversalProperty.isLeftExact_and_coveringCondition_yoneda_comp]
