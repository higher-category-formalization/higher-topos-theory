module

import HigherToposTheory

open HigherToposTheory

-- Topological localizations and the sheaves of a topology (HTT §6.2.2)
example : List Lean.Name :=
  [``HigherToposTheory.IsTopologicalReflectiveSubcategory,
    ``HigherToposTheory.coveringMonos,
    ``HigherToposTheory.IsSiteSheaf,
    ``HigherToposTheory.siteSheaves,
    ``HigherToposTheory.topologyOfClass,
    ``HigherToposTheory.stronglySaturatedClosure_coveringMonos_topologyOfClass]
