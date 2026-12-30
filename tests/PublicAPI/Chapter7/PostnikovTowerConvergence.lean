module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

example : List Lean.Name :=
  [``IsInfinityTopos.exists_isLimitDiagram_pretower,
    ``IsInfinityTopos.connectivityAmbient,
    ``IsInfinityTopos.isNConnective_succ_of_isLocalizationMorphism,
    ``IsInfinityTopos.hasConvergentPostnikovTowers_of_limitTowerLegsConnective,
    ``IsInfinityTopos.hasConvergentPostnikovTowers_of_limitTowerBaseConnective,
    ``IsInfinityTopos.isPostnikovTower_of_isLimitTower,
    ``IsLimitTower.shift,
    ``IsLimitTower.exists_lift,
    ``homMk_towerLeg_succ_comp_towerStep,
    ``HasNConnectiveLifts,
    ``limitTowerBaseConnective_zero_of_covers,
    ``IsLimitTower.exists_diagonalTower_isNConnective_succ_iff,
    ``IsInfinityTopos.exists_isLimitDiagram_horn22,
    ``IsInfinityTopos.hasConvergentPostnikovTowers_of_covers,
    ``IsInfinityTopos.hasConvergentPostnikovTowers_of_covers_of_parallelEquivalences,
    ``diagonalTowerStepsConnective,
    ``PullbackOfParallelEquivalences,
    ``DiagonalTowerStepsConnective,
    ``isNConnective_towerLeg_shift_iff,
    ``LimitTowerLegsConnective,
    ``LimitTowerBaseConnective,
    ``IsLimitTower]
