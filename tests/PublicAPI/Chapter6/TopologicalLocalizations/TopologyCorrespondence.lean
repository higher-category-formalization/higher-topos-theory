module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Grothendieck topologies and topological localizations (HTT Proposition 6.2.2.17)
example : List Lean.Name := [
  ``isLeftExactSheafification,
  ``isTopologicalStronglySaturated_sheafClass,
  ``topologyEquivTopologicalClasses,
  ``coe_topologyEquivTopologicalClasses_apply,
  ``topologyEquivTopologicalClasses_symm_apply,
  ``invertedArrows_comp_eq_of_isFullyFaithful,
  ``isLocal_invertedArrows_iff_of_leftAdjoint,
  ``isLocal_coveringMonos_iff_isLocal_sheafClass,
  ``isClosedUnderIsomorphisms_siteSheafProperty,
  ``TopologicalLocalizationsOfPresheaves,
  ``topologyEquivTopologicalLocalizations,
  ``coe_topologyEquivTopologicalLocalizations_apply,
  ``siteSheafProperty_injective,
  ``exists_siteSheafProperty_eq]
