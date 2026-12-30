module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Plus construction for sites: cofinality and the unit (HTT Remarks 6.2.2.10 and 6.2.2.13)
example : List Lean.Name := [
  ``isCofinal_plusFiberToOverPullback,
  ``areHomotopic_plusComparisonLeft,
  ``plusUnit_triangle]
