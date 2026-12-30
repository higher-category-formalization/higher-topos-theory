module

import HigherToposTheory

/-!
Public API check for `HigherToposTheory.Chapter7.NisnevichHomotopyDimension` (HTT Remark 7.2.4.22).
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.NisnevichHomotopyDimension.IsNisnevichKanSheaf,
    ``HigherToposTheory.NisnevichHomotopyDimension.IsLocallyNisnevichConnective,
    ``HigherToposTheory.NisnevichHomotopyDimension.IsNisnevichKanSheaf.restrictBase,
    ``HigherToposTheory.NisnevichHomotopyDimension.IsLocallyNisnevichConnective.restrictBase,
    ``HigherToposTheory.NisnevichHomotopyDimension.nisnevichFiberSheaf,
    ``HigherToposTheory.NisnevichHomotopyDimension.nisnevichFiberSheaf_isNisnevichKanSheaf,
    ``HigherToposTheory.NisnevichHomotopyDimension.IsLocallyNisnevichConnective.nisnevichFiberSheaf_sub,
    ``HigherToposTheory.NisnevichHomotopyDimension.nonempty_globalSections_of_locallyNisnevichConnective,
    ``HigherToposTheory.NisnevichHomotopyDimension.topologicalKrullDim_le_of_etale,
    ``HigherToposTheory.NisnevichHomotopyDimension.nonempty_sections_of_locallyNisnevichConnective,
    ``HigherToposTheory.NisnevichHomotopyDimension.isKanConnective_sections_of_locallyNisnevichConnective ]
