module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Pointwise formulas for the plus construction (HTT Remarks 6.2.2.10 and 6.2.2.11)
example : List Lean.Name := [
  ``exists_colimitDiagram_of_isLeftKan_toTerminal,
  ``exists_limitDiagram_projectionRightExtension_fiber,
  ``exists_limitDiagram_projectionRightExtension_sieve,
  ``exists_colimitDiagram_forgetLeftExtension_fiber]
