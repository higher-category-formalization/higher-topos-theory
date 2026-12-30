module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Membership in RTop (HTT Definition 6.3.1.5 (1), (3))
example : List Lean.Name := [
  ``HigherToposTheory.ProperGeometricMorphisms.mem_rTop_vertex_iff,
  ``HigherToposTheory.ProperGeometricMorphisms.isGeometricMorphismEdge_iff,
  ``HigherToposTheory.ProperGeometricMorphisms.mem_rTop_edge_iff,
  ``HigherToposTheory.ProperGeometricMorphisms.mem_rTop_edgeEquiv_symm_iff]
