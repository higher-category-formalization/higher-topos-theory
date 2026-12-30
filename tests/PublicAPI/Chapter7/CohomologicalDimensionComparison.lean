module

import HigherToposTheory

open HigherToposTheory

-- Canonical-vs-EM cohomological dimension bridge (HTT Corollary 7.2.2.30)
example : List Lean.Name := [
  ``hasCohomologicalDimensionLE_of_hasEilenbergMacLaneCohomologicalDimLE,
  ``HomotopyVsCohomologicalDim.HasEilenbergMacLaneCohomologicalDimLE.hasCohomologicalDimensionLE,
  ``hasCohomologicalDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE,
  ``HasCohomologicalDimensionLE.hasEilenbergMacLaneCohomologicalDimLE,
  ``isFinal_of_isLoopObject,
  ``hasCohomologicalDimensionLE_bot_of_forall_isFinal_of_two_le,
  ``IsInfinityTopos.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_truncatedSections,
  ``IsInfinityTopos.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE_of_truncatedSections,
  ``IsInfinityTopos.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_gerbeObstructionClasses,
  ``IsInfinityTopos.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE_of_gerbeObstructionClasses]
