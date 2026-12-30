module

import HigherToposTheory

open HigherToposTheory.simplicialCover

example : List Lean.Name :=
  [ ``standardIsoNerveCodiscrete
  , ``standardIsoNerveCodiscrete_obj
  , ``standardCoverFunctor
  , ``standardCoverFunctor_map
  , ``standardNerveProjection
  , ``standardProjection
  , ``standardIsoNerveCodiscrete_comp_standardNerveProjection
  , ``mulLeft_comp_standardIsoNerveCodiscrete
  , ``standardTerminal_rlp
  , ``standardKanComplex
  , ``standardContractible
  ]
