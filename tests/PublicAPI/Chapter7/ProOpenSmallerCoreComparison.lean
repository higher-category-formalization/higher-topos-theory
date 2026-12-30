module

import HigherToposTheory

open HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

example : List Lean.Name :=
  [``nestedInclusion, ``nestedFilter, ``core_nestedFilter, ``nestedCoreHomeomorph,
   ``inclusion_comp_nestedCoreHomeomorph, ``traceNbhds, ``isCofinal_traceNbhds,
   ``nestedDirectImage_eq, ``exists_nestedPullbackComparison, ``nestedCoreOpen,
   ``le_trace_nestedCoreOpen_iff, ``exists_isColimitDiagram_nestedTrace_of_ambientSheaf,
   ``exists_isColimitDiagram_nestedDirect, ``ambientNeighborhoodUnit,
   ``ambientNeighborhoodUnit_component, ``exists_nestedCoconePrism]
