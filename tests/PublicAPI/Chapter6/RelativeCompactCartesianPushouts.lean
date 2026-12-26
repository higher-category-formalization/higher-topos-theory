module

import HigherToposTheory

open HigherToposTheory

-- Relative compactness in Cartesian transformations of pushout squares (HTT 6.1.6.6)
example : List Lean.Name :=
  [``isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares, ``cartesianPushoutComponent,
    ``cartesianPushoutVertex, ``isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares_of_le,
    ``RelativeCompactCartesianPushout.exists_cartesianTestPullback,
    ``RelativeCompactCartesianPushout.isKappaCompactObject_apexSource_of_cartesianColimitCone,
    ``RelativeCompactCartesianPushout.isRelativelyKappaCompact_apex_of_testPullbacks]
