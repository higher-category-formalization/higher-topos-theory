module

import HigherToposTheory

open HigherToposTheory.HypercoverDisplayedColimit

example : List Lean.Name :=
  [``spaceColimitSectionAdjunction, ``colimitAdjunction_unit, ``spaceColimitUnit_edge,
    ``exists_colimitComparisonEdge, ``colimitComparison_cocone, ``spaceColimitLeg_class]
