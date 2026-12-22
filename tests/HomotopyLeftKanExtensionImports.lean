module

import HigherToposTheory.Chapter1.HomotopyLeftKanReplacement

open HigherToposTheory HomotopyLeftKanReplacement

example : List Lean.Name := [
  ``IsFiberedInSets,
  ``isCofiberedInSets_op_iff,
  ``IsFiberedInSets.projectiveCofibrations_restriction,
  ``costructuredArrow_proj_isFiberedInSets,
  ``IsHomotopyLeftKanExtension,
  ``isHomotopyColimit_iff_of_projectiveReplacement,
  ``isHomotopyLeftKanExtension_iff,
  ``isHomotopyLeftKanExtension_iff_of_projectiveReplacement,
  ``isHomotopyLeftKanExtension_star_iff,
  ``isHomotopyLeftKanExtension_lanUnit,
  ``exists_replacement_isHomotopyLeftKanExtension_lanUnit,
  ``ProjectiveCofibrantReplacement.lan_comparison_app,
  ``not_isHomotopyLeftKanExtension_singletons]
