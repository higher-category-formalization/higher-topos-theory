module

import HigherToposTheory

open HigherToposTheory

-- Pro-open subspaces cut out by compact-open filters
example : List Lean.Name := [
  ``ProOpenSheafRestriction.CompactOpenFilter,
  ``ProOpenSheafRestriction.CompactOpenFilter.core,
  ``ProOpenSheafRestriction.CompactOpenFilter.exists_mem_disjoint,
  ``ProOpenSheafRestriction.CompactOpenFilter.mem_iff_core_subset,
  ``ProOpenSheafRestriction.CompactOpenFilter.mem_nbhds_core_iff,
  ``ProOpenSheafRestriction.CompactOpenFilter.isOpen_isCompact_iff_exists_trace,
  ``ProOpenSheafRestriction.CompactOpenFilter.exists_trace_subset,
  ``ProOpenSheafRestriction.CompactOpenFilter.isSpectralMap_val,
  ``ProOpenSheafRestriction.CompactOpenFilter.spectralSpace_core,
  ``ProOpenSheafRestriction.CompactOpenFilter.exists_mem_simultaneous_shrink,
  ``ProOpenSheafRestriction.CompactOpenFilter.exists_simultaneous_lift,
  ``ProOpenSheafRestriction.nbhds,
  ``ProOpenSheafRestriction.directedOn_nbhds,
  ``ProOpenSheafRestriction.exists_mem_nbhds_subset,
  ``ProOpenSheafRestriction.compactSpace_constructibleTopology]
