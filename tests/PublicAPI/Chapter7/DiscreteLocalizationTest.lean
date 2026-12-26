module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.HomotopyCategorySheaves

example : List Lean.Name := [
  ``discreteCoveringMonos,
  ``small_discreteCoveringMonos,
  ``discreteCoveringMonos_subset_discreteCoveringMaps,
  ``sheafClass_subset_invertedArrows_iff_range_le,
  ``sheafClass_subset_invertedArrows_iff_discreteCoveringMonos,
  ``IsTopologicalStronglySaturated.subset_invertedArrows_iff_discreteCoveringMonos,
  ``IsTopologicalStronglySaturated.mem_iff_forall_inverts_discreteCoveringMonos,
  ``IsTopologicalStronglySaturated.discreteCoveringMonos_subset,
  ``IsTopologicalLocalization.exists_small_discrete_monomorphisms]
