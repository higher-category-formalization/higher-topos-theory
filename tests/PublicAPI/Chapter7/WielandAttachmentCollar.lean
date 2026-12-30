import HigherToposTheory

open HigherToposTheory.SphereAttachment

example : List Lean.Name := [
  ``collar_union_openCell, ``isOpen_collar, ``isOpen_openCell_range,
  ``bottomInCollar, ``retract_bottom, ``retract_cell, ``collarEquiv,
  ``collarHomotopy_bottom, ``collarHomotopy_cell, ``collarHomotopy_height,
  ``diskMotion_norm, ``overlapChart, ``overlapChart_val, ``isPathConnected_overlap]
