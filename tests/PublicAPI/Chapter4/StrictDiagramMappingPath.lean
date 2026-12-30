import HigherToposTheory

open HigherToposTheory.StrictDiagramMappingPath

example : List Lean.Name :=
  [``GraphFactorization, ``mappingPathFactorization, ``exists_graphFactorization,
   ``GraphFactorization.unit_first, ``GraphFactorization.unit_weakEquivalence,
   ``GraphFactorization.isFibrant_middle_iff, ``GraphFactorization.last_fibration_iff]
