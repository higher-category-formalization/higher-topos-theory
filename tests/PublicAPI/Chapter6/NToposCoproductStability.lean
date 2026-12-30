module

import HigherToposTheory

open HigherToposTheory

-- `G` preserves coproducts into canonical sheaves, and the second half of HTT Proposition 6.4.3.6
example : List Lean.Name := [
  ``SiteSheaves.exists_comp_eq_of_isLocalEquivalence,
  ``SiteSheaves.isLocalEquivalence_of_isLocallySurjective_of_isMonomorphism_valueAt,
  ``SiteSheaves.isLocallySurjective_coproductComparison,
  ``SiteSheaves.isMonomorphism_valueAt_coproductComparison,
  ``SiteSheaves.exists_comp_eq_of_isCoproductDiagram,
  ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_hasDisjointCoproducts]
