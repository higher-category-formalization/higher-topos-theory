module

import HigherToposTheory

-- LocalicSheafRestriction (HTT Lemma 6.4.5.6)
example : List Lean.Name :=
  [``HigherToposTheory.isInfinityTopos_of_isTopologicalLocalization_presheaves,
    ``HigherToposTheory.mem_of_pullback_representables_ambient,
    ``HigherToposTheory.isLocalic_of_isTopologicalLocalization_presheaves,
    ``HigherToposTheory.isLocalic_siteSheaves,
    ``HigherToposTheory.isLocalic_sheavesOnSite]
