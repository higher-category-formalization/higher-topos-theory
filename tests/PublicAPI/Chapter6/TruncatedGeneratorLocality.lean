module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Locality of a right adjoint tested on truncated objects
example : List Lean.Name := [
  ``IsQuasicategoryLeftAdjoint.forall_isIso_map_iff_truncated_isLocal,
  ``IsQuasicategoryLeftAdjoint.forall_isLocal_iff_truncated_isLocal,
  ``IsQuasicategoryLeftAdjoint.exists_factor_localObjects_of_truncated_isLocal,
  ``GrothendieckSiteSheaves.coveringSubobjectMaps_truncated_endpoints,
  ``GrothendieckSiteSheaves.exists_rightAdjoint_factor_of_truncated_isSheaf]
