module

import HigherToposTheory

open HigherToposTheory.DerivedHypercoverColimit

example : List Lean.Name :=
  [``coefficientDiagram, ``coefficientDiagram_vertex, ``coefficientDiagram_restrict_small,
    ``inverse_limit_reindex, ``coefficient_colimit_reindex,
    ``exists_inverse_limit, ``exists_coefficient_colimit]
