module

import HigherToposTheory

-- StrictKanLimitRecognition (HTT Theorem 4.2.4.1 for strict cocones and cones of Kan complexes; Remark A.3.3.13)
example : List Lean.Name :=
  [``HigherToposTheory.isHomotopyLimit_iff_forall_covariantHom,
    ``HigherToposTheory.isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition]
