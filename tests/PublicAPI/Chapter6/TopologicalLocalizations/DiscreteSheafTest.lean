module

import HigherToposTheory

open HigherToposTheory

-- Discrete sheaf test for covering sieves (HTT 6.2.2.16, 6.2.2.17)
example : List Lean.Name :=
  [``HigherToposTheory.mem_isLocalEquivalence_coveringMonos_monoOfSieve_iff,
    ``HigherToposTheory.eq_of_isSiteSheaf_iff]
