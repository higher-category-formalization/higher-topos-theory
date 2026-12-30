module

import HigherToposTheory

open HigherToposTheory.PosetHomotopyColimits

example : List Lean.Name := [
  ``strictCoconeNerve_whisker,
  ``isColimitDiagram_strictCoconeNerve_whisker_index_iff,
  ``exhibitsHomotopyColimit_whisker_index_iff,
  ``bifibrantCocone_exhibitsHomotopyColimit_whisker_index_iff
]
