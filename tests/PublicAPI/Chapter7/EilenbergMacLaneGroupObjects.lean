module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.eilenbergMacLaneGroupObjects,
  ``HigherToposTheory.mem_eilenbergMacLaneGroupObjects_iff,
  ``HigherToposTheory.eilenbergMacLaneGroupObjects_le_groupObjects,
  ``HigherToposTheory.eilenbergMacLaneGroupObjectsForget,
  ``HigherToposTheory.ConnectivityAmbient.isEilenbergMacLaneObject_succ_iff_cechUnderlyingGroupoid,
  ``HigherToposTheory.ConnectivityAmbient.exists_eilenbergMacLaneGroupObject_of_isEilenbergMacLaneObject,
  ``HigherToposTheory.ConnectivityAmbient.exists_isEilenbergMacLaneObject_of_isEffectiveGroupoid,
  ``HigherToposTheory.ConnectivityAmbient.essImage_cechUnderlyingGroupoid_eilenbergMacLaneObjects,
  ``HigherToposTheory.IsInfinityTopos.exists_eilenbergMacLaneGroupObject_of_isEilenbergMacLaneObject,
  ``HigherToposTheory.IsInfinityTopos.essImage_cechUnderlyingGroupoid_eilenbergMacLaneObjects]
