module

import HigherToposTheory

-- ColorFiberMarkedAnodyne (used for HTT Proposition 3.3.4.2, (2) ⇔ (3))
example : List Lean.Name :=
  [``HigherToposTheory.MarkedSSet.overTest_markedAnodyne_of_isPullback_final,
    ``HigherToposTheory.MarkedSSet.markedAnodyne_baseChangeTotal_leftConeBase]
