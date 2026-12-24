module

import HigherToposTheory.Chapter4.StrictKanHomotopyColimits

open HigherToposTheory

example : List Lean.Name := [
  ``RelativeNerve.leftAdjointCocone,
  ``RelativeNerve.leftAdjointIsColimit,
  ``RelativeNerve.cofibrantReplacement,
  ``isHomotopyColimit_kanQuillen_iff,
  ``isHomotopyColimit_iff_relativeNerveCoconeMap,
  ``isHomotopyColimit_opFunctor_mapCocone_iff,
  ``isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit,
  ``isColimitDiagram_strictKanCoconeNerve_iff_relativeNerve]
