module

import HigherToposTheory

open HigherToposTheory.EnrichedPresheafWeightedRealization

example : List Lean.Name := [
  ``isCofibrant_representable_of_projective,
  ``component_unit_comp_realizationRepresentableIso,
  ``component_unit_comp_comparison,
  ``componentwise_unit_representable_iff,
  ``weakEquivalence_unit_representables_iff,
  ``isIso_derivedUnit_representable_iff]
