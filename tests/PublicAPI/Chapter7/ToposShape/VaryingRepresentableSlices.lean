module

import HigherToposTheory

open HigherToposTheory.ToposShape

example : List Lean.Name := [
  ``spacesToProSpacesLifted,
  ``nonempty_toposShape_spaceSliceMorphism_iso,
  ``nonempty_coherentShapeFunctor_spaceSliceVertex_iso,
  ``FixedSliceRepresentability,
  ``RepresentableSliceArrowFamily,
  ``RepresentableSliceArrowFamily.sliceDiagram,
  ``RepresentableSliceArrowFamily.nonempty_stage_iso,
  ``RepresentableSliceArrowFamily.counit,
  ``exists_representableSliceArrowFamily]
