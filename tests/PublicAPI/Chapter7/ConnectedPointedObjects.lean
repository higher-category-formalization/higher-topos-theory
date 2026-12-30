module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.connectedPointedObjects,
  ``HigherToposTheory.arrowVertexOfEdge_mem_connectedPointedObjects_iff,
  ``HigherToposTheory.cechUnderlyingGroupoidConnectedPointed,
  ``HigherToposTheory.ConnectivityAmbient.isEffectiveEpimorphism_pointed_iff_isConnectedObject,
  ``HigherToposTheory.ConnectivityAmbient.isTruncatedObject_iff_pointed,
  ``HigherToposTheory.ConnectivityAmbient.isNConnectiveObject_succ_iff_pointed,
  ``HigherToposTheory.ConnectivityAmbient.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_effectiveGroupObjects]
