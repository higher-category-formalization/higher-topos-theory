module

import HigherToposTheory

open HigherToposTheory

-- Universal colimits in an n-topos in every ambient universe (HTT 6.4.4.6)
example : List Lean.Name :=
  [``HigherToposTheory.IsNTopos.hasSmallUniversalColimits_anyUniverse,
    ``HigherToposTheory.IsInfinityTopos.hasSmallUniversalColimits_truncatedObjects_anyUniverse]
