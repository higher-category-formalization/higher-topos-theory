module

import HigherToposTheory

open HigherToposTheory

-- Sieves as subobjects of representables (HTT §6.2.2)
example : List Lean.Name :=
  [``HigherToposTheory.representableSubobjectClassesEquivSieve,
    ``HigherToposTheory.monoOfSieve]
