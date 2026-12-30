module

import HigherToposTheory

-- LeftConeCartesianRestriction (HTT Proposition 3.3.4.2, (2) ⇔ (3))
example : List Lean.Name :=
  [``HigherToposTheory.MarkedSSet.leftConeRestrictionInclusion,
    ``HigherToposTheory.MarkedSSet.isCartesianEquivalence_leftConeRestrictionInclusion_iff]
