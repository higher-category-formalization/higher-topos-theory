module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PostnikovTowerLimits
example : List Lean.Name :=
  [``towerConeChart,
    ``isLimitDiagram_towerConeChart_of_isPostnikovTower_of_isTruncatedObject]
