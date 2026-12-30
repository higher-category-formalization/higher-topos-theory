module

import HigherToposTheory.Chapter5.PostnikovTowerLimits

open HigherToposTheory

example : List Lean.Name :=
  [``isLimitDiagram_of_forall_isEquivalenceEdge, ``towerConeChart,
   ``isLimitDiagram_towerConeChart_of_isEquivalenceEdge,
   ``isLimitDiagram_towerConeChart_of_isPostnikovTower,
   ``isLimitDiagram_towerConeChart_of_isPostnikovTower_of_isTruncatedObject]
