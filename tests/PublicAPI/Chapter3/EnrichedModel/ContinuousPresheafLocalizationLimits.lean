import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``isLocallyPresentable_enrichedContinuousPresheaves,
    ``IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_continuousPresheaves]
