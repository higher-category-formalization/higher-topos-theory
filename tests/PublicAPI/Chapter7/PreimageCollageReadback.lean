module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent in
example : List Lean.Name := [
  ``rankOneImageCollageEquiv,
  ``preimageCollageReadbackCone,
  ``isColimitDiagram_preimageCollageReadbackCone,
  ``preimageCollageReadbackCone_stage,
  ``preimageCollageReadbackCone_apex,
  ``preimageCollageReadbackCone_collapse]
