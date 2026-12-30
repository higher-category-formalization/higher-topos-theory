module

import HigherToposTheory

open HigherToposTheory

-- GiraudTheorem (HTT Proposition 6.1.5.3, Theorem 6.1.0.6)
example : List Lean.Name :=
  [``exists_finiteLimitPresheafLocalization_of_giraudAxioms, ``isInfinityTopos_of_giraudAxioms,
    ``isInfinityTopos_iff_giraudAxioms, ``giraudAxioms_of_hasColimitDescent,
    ``isInfinityTopos_of_hasColimitDescent, ``isInfinityTopos_tfae]
