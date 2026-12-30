module

import HigherToposTheory

open HigherToposTheory

-- Gerbes and cohomological dimension (HTT Theorem 7.2.2.29, Corollary 7.2.2.30)
example : List Lean.Name := [
  ``GerbeObstructionClasses,
  ``IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_subsingleton,
  ``IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_hasCohomologicalDimensionLE,
  ``IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_hasEilenbergMacLaneCohomologicalDimLE,
  ``IsInfinityTopos.hasCohomologicalDimensionLE_of_hasTruncatedConnectiveGlobalSections,
  ``IsInfinityTopos.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections,
  ``IsInfinityTopos.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_of_gerbeObstructionClasses]
