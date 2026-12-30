module

import HigherToposTheory

open HigherToposTheory

-- Left exact localizations of n-topoi are topological (HTT Proposition 6.4.1.6)
example : List Lean.Name :=
  [``IsNTopos.isTopologicalLocalization]
