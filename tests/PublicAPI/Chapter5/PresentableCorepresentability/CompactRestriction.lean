module

import HigherToposTheory

open HigherToposTheory PresentableCorepresentability

example : List Lean.Name :=
  [``exists_edge_from_presentableCompactStage, ``exists_leftCone_presentableCompactSlice_over,
    ``isKappaCofiltered_presentableCompactSlice_over, ``isCofinal_op_presentableCompactSlice]
