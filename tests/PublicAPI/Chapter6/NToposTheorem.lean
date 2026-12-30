module

import HigherToposTheory

open HigherToposTheory

-- HTT Theorem 6.4.1.5, full six-way characterization of n-topoi (Hub #4244)
example : List Lean.Name :=
  [``SatisfiesNToposGiraudAxioms,
    ``isEffectiveGroupoid_of_equivalent_zeroCategory,
    ``htt6415_four_imp_six_zero,
    ``htt6415_four_imp_six_all,
    ``htt6415_six_imp_one_all,
    ``htt6415_tfae]
