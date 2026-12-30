module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``AdjoinArrows.of, ``AdjoinArrows.edge, ``AdjoinArrows.lift,
    ``AdjoinArrows.lift_map_of, ``AdjoinArrows.lift_map_edge,
    ``AdjoinArrows.exists_extendFactorization,
    ``OriginalOrdinaryStrictification.exists_strict_of_adjoin_arrows]
