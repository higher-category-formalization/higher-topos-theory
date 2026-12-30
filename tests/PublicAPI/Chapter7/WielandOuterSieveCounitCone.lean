import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite

example : List Lean.Name := [
  ``orbitOuterExtensionDiagram, ``orbitOuterCounitHomotopy, ``orbitOuterCounitHomotopy_cylinder,
  ``OrbitOuterCounitCone, ``OrbitOuterCounitCone.target, ``OrbitOuterCounitCone.target_base,
  ``OrbitOuterCounitCone.target_point, ``exists_orbitOuterCounitCone,
  ``OrbitOuterCounitCone.exists_comparison]
