module

import HigherToposTheory

open HigherToposTheory

-- Universal colimits in an n-topos (HTT 6.4.4.6)
example : List Lean.Name :=
  [``HigherToposTheory.IsNTopos.hasSmallUniversalColimits,
    ``HigherToposTheory.IsInfinityTopos.hasSmallUniversalColimits_truncatedObjects]
