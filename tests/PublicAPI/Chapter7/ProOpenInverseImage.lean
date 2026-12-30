module

import HigherToposTheory

open HigherToposTheory

-- Inverse images to pro-open subspaces of spectral spaces
example : List Lean.Name := [
  ``ProOpenSheafRestriction.collageMap,
  ``ProOpenSheafRestriction.CompactOpenFilter.trace,
  ``ProOpenSheafRestriction.CompactOpenFilter.exists_inf_le,
  ``ProOpenSheafRestriction.CompactOpenFilter.extension,
  ``ProOpenSheafRestriction.CompactOpenFilter.extensionDiagram,
  ``ProOpenSheafRestriction.CompactOpenFilter.traceExtension_isLeftAdjoint,
  ``ProOpenSheafRestriction.CompactOpenFilter.isLeftExact_traceExtension,
  ``ProOpenSheafRestriction.CompactOpenFilter.isColimitDiagram_extensionDiagram,
  ``ProOpenSheafRestriction.CompactOpenFilter.isFinal_extensionDiagram_target_bot,
  ``ProOpenSheafRestriction.CompactOpenFilter.isCompactOpenSheaf_extension,
  ``ProOpenSheafRestriction.CompactOpenFilter.isCompactOpenSheaf_comp_trace,
  ``ProOpenSheafRestriction.CompactOpenFilter.compactOpenExtension,
  ``ProOpenSheafRestriction.CompactOpenFilter.compactOpenTrace,
  ``ProOpenSheafRestriction.CompactOpenFilter.compactOpenExtension_isLeftAdjoint,
  ``ProOpenSheafRestriction.CompactOpenFilter.inclusion,
  ``ProOpenSheafRestriction.CompactOpenFilter.sheafDirectImage_coherentSheafRestriction,
  ``ProOpenSheafRestriction.CompactOpenFilter.areHomotopic_sheafPullback_coherentSheafRestriction,
  ``ProOpenSheafRestriction.CompactOpenFilter.exists_isColimitDiagram_sheafPullback_of_iff,
  ``ProOpenSheafRestriction.CompactOpenFilter.exists_isColimitDiagram_sheafPullback,
  ``ProOpenSheafRestriction.CompactOpenFilter.exists_isColimitDiagram_sheafPullback_top]
