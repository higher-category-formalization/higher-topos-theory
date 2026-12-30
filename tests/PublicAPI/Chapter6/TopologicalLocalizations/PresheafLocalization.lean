module

import HigherToposTheory

open HigherToposTheory

-- Small-set localizations of presheaves (HTT 5.5.4.15)
example : List Lean.Name :=
  [``HigherToposTheory.isLocalEquivalence_coveringMonos_iff_mem_stronglySaturatedClosure,
    ``HigherToposTheory.isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves]
