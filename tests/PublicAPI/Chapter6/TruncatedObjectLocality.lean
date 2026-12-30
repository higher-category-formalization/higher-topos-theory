module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Locality of zero-truncated targets through the ordinary homotopy category (Hub #3944)
example : List Lean.Name :=
  [``HigherToposTheory.isIso_homotopyHomPrecompose_iff_bijective,
    ``HigherToposTheory.isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose,
    ``HigherToposTheory.LocalEquivalences.isEquivalenceEdge_representedEdge_iff_bijective,
    ``HigherToposTheory.LocalEquivalences.isLocal_iff_bijective_homMk_comp]
