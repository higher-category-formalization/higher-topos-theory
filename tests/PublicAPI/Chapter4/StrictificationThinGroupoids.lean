module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``ReedyCategory.ofIsDiscrete, ``ReedyCategory.ofIsDiscrete_hasTrivialEndomorphisms,
    ``thinGroupoidComponentsFullyFaithful, ``isThin_groupoid_of_faithful_into_reedy,
    ``OriginalOrdinaryStrictification.exists_strict_of_thin_groupoid]
