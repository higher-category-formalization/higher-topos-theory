module

import HigherToposTheory

open HigherToposTheory

-- Filtered colimits and compact objects in Joyal homotopy pullbacks (HTT Lemma 5.4.5.7)
example : List Lean.Name := [
  ``IsJoyalHomotopyCartesian.hasSmallKappaFilteredColimits,
  ``IsJoyalHomotopyCartesian.isColimitDiagram_iff_of_smallKappaContinuous,
  ``IsJoyalHomotopyCartesian.isSmallKappaContinuous_fst,
  ``IsJoyalHomotopyCartesian.isSmallKappaContinuous_snd,
  ``IsJoyalHomotopyCartesian.geometric_corepresentingConeComparison,
  ``IsJoyalHomotopyCartesian.isKappaCompactObject,
  ``IsJoyalHomotopyCartesian.smallKappaFilteredColimits_and_compactObjects_of_isSmallKappaContinuous,
  ``IsJoyalHomotopyCartesian.hasKappaFilteredColimits,
  ``IsJoyalHomotopyCartesian.isKappaContinuous_fst,
  ``IsJoyalHomotopyCartesian.isKappaContinuous_snd,
  ``IsJoyalHomotopyCartesian.isKappaCompactObject_of_isKappaContinuous
]
