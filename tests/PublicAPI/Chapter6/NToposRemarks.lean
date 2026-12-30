module

import HigherToposTheory

open HigherToposTheory

-- n-topoi as n-categories of sheaves on n-category sites (HTT Remark 6.4.1.7)
example : List Lean.Name :=
  [``truncatedSiteSheaves,
    ``exists_topologicalLocalization_sheavesOnSite,
    ``isInfinityTopos_sheavesOnSite,
    ``isNTopos_truncatedSiteSheaves,
    ``IsNTopos.exists_nCategory_leftExactLocalization,
    ``IsNTopos.exists_siteSheafEquivalence_with_finiteLimits,
    ``IsNTopos.exists_siteSheafEquivalence,
    ``isNTopos_iff_exists_siteSheafEquivalence,
    ``IsNTopos.exists_infinityTopos_truncatedObjects_equivalence]
