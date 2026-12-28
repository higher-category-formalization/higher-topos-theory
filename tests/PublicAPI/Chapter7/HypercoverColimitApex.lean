module

import HigherToposTheory

open HigherToposTheory.HypercoverDisplayedColimit

example : List Lean.Name :=
  [``displayedCocone, ``restrictedColimitConeApexIso_cocone, ``restrictedColimitIso_unit,
    ``restrictedComparison_cocone, ``restrictedComparison_leg]
