module

import HigherToposTheory

/-! Public import checks for the Joyal homotopy equalizer of a tower in every universe. -/

example : List Lean.Name :=
  [``HigherToposTheory.AmbientTower.towerProduct,
   ``HigherToposTheory.AmbientTower.towerShift,
   ``HigherToposTheory.AmbientTower.towerDiagShift,
   ``HigherToposTheory.AmbientTower.towerCoherentEval,
   ``HigherToposTheory.AmbientTower.towerHomotopyEqualizer,
   ``HigherToposTheory.AmbientTower.towerToHomotopyEqualizer,
   ``HigherToposTheory.AmbientTower.categoricalFibrations_towerCoherentEval,
   ``HigherToposTheory.AmbientTower.exists_categoricalEquivalence_towerLimit_homotopyEqualizer]
