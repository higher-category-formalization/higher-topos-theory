module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- CyclicPeriodicBarHomotopy
example : List Lean.Name :=
  [``CyclicPeriodicBarHomotopy.homotopyZeroOfAugmentedExact,
    ``CyclicPeriodicBarHomotopy.homotopyOfAugmentedExact,
    ``CyclicPeriodicBarHomotopy.pullbackHomCochainsHomotopy,
    ``CyclicPeriodicBarHomotopy.precomposeHomCochains,
    ``CyclicPeriodicBarHomotopy.pullbackHomCochains_precompose,
    ``CyclicPeriodicBarHomotopy.pullbackHomCochains_postcompose,
    ``CyclicPeriodicBarHomotopy.precomposeHomCochains_id,
    ``CyclicPeriodicBarHomotopy.precomposeHomotopyEquiv,
    ``CyclicPeriodicBarHomotopy.homotopyIntoRestrictedResolution,
    ``CyclicPeriodicBarHomotopy.periodicToBar,
    ``CyclicPeriodicBarHomotopy.periodicBarQuotientHomotopy,
    ``CyclicPeriodicBarHomotopy.periodicHomologyIso,
    ``CyclicPeriodicBarHomotopy.periodicHomologyIso_natural]
