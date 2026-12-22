module

import HigherToposTheory.Chapter3.EnrichedModel.KanLocalFibrations

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``IsLocallyFibrant, ``HasHomFibrations, ``IsEnrichedEquivalence, ``IsLocalFibration,
    ``homotopyFunctor_map_homotopyArrow, ``isEnrichedEquivalence_map_iff,
    ``weakEquivalences_isMonoidal_of_monoidalLocalization, ``isLocalFibration_kan_iff,
    ``isLocalFibration_kan_iff_strictEquivalenceLifting]
