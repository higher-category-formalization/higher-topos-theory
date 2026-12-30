module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent in
example : List Lean.Name := [
  ``compactOpenImageCollage,
  ``compactOpenImageCollageOpen,
  ``compactOpenImageCollageCompact,
  ``compactOpenImageCollageMap,
  ``compactOpenImageCollageMap_le_open,
  ``IsCompactImageCollageOpen,
  ``isColimitDiagram_compactOpenImageCollage_iff,
  ``isPointwiseLeftKan_comp_compactOpenImageCollageMap,
  ``compactOpenImageCollageInclusion,
  ``isPointwiseLeftKan_comp_compactOpenImageCollageInclusion,
  ``areHomotopic_compactOpenImageCollage_of_restrict_eq]
