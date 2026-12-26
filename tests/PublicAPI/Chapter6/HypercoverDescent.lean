module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``hypercoverRealizationArrows,
  ``IsInfinityTopos.hypercoverRealizationArrows_eq,
  ``IsInfinityTopos.hypercomplete_iff_effectiveHypercoverings,
  ``IsInfinityTopos.mem_hypercompletion_iff_isLocal_hypercoverRealizationArrows,
  ``IsInfinityTopos.isLocalizationAt_hypercoverRealizationArrows,
  ``IsInfinityTopos.exists_isLocalizationAt_hypercoverRealizationArrows,
  ``IsInfinityTopos.isNConnectiveObject_overcategoryVertex_iff_anyUniverse,
  ``IsInfinityTopos.hypercoverRealizationArrows_eq_anyUniverse,
  ``IsInfinityTopos.hypercomplete_iff_effectiveHypercoverings_anyUniverse,
  ``IsInfinityTopos.mem_hypercompletion_iff_isLocal_hypercoverRealizationArrows_anyUniverse,
  ``IsInfinityTopos.exists_isLocalizationAt_hypercoverRealizationArrows_anyUniverse]
