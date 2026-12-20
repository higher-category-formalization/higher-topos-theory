module

import HigherToposTheory.Chapter7.CellularSimplicialPresheaf

open HigherToposTheory HigherToposTheory.CellularPresheaf

example : List Lean.Name := [
  ``OrderedSimplexFactors,
  ``exists_principalSupport_empty_iff,
  ``stageComparison_weakEquivalences,
  ``stage_simplex_support,
  ``completedInclusion,
  ``completed_principalSupport,
  ``completed_allFinsets_iff,
  ``completed_bottom_pushout,
  ``stageToCompleted_projectiveCofibration,
  ``initialToStages_mem_weakSaturation,
  ``initialToStages_projectiveCofibration,
  ``completed_projectivelyCofibrant,
  ``completedHomotopyIso,
  ``exists_cellularSimplicialPresheaf]
