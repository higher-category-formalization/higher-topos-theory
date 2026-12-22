module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsJoyalHomotopyPullback.hasKappaFilteredColimits,
    ``IsJoyalHomotopyPullback.kappaContinuous_projections,
    ``IsJoyalHomotopyPullback.colimitDiagrams_ulift,
    ``IsJoyalHomotopyCartesian.corepresentingLeftFibration,
    ``IsJoyalHomotopyCartesian.corepresentingLeftFibrationAtVertex,
    ``geometric_corepresentingConeComparison_iff_cofinal_restriction,
    ``isColimitDiagram_iff_geometric_corepresentingConeComparison,
    ``isProjectiveKanQuillenHomotopyPullback_of_objectwise,
    ``IsJoyalHomotopyCartesian.smallKappaFilteredColimits_and_compactObjects,
    ``HasSmallKappaFilteredColimits.exists_colimit,
    ``CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits,
    ``CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff]
