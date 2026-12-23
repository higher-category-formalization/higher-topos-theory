module

import HigherToposTheory

open HigherToposTheory.FunctorAccessibility

example : List Lean.Name :=
  [``joinCommaIsoFullSlice,
   ``exists_compactGeneratorSliceColimit_over,
   ``joinCommaOfCone_source,
   ``joinCommaOfCone_canonicalCone,
   ``isColimitDiagram_joinCommaCone_iff_of_cofinal_presentation]
