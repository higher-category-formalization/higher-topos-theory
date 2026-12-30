module

import HigherToposTheory.Chapter5.ConvergentPostnikovTowerLimits

open HigherToposTheory.PostnikovTowers

example : List Lean.Name :=
  [``simplicialLeftConeDiagram_comp_towerConeChart,
   ``isFullyFaithful_restriction_of_hasConvergentPostnikovTowers,
   ``isLimitDiagram_of_hasConvergentPostnikovTowers,
   ``isLimitDiagram_of_isInfinityTopos_of_hasConvergentPostnikovTowers]
