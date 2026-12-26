module

import HigherToposTheory

-- InfinityConnectiveFiniteLimits (∞-connective objects are closed under finite limits; used for HTT Lemma 6.5.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.stableUnderColimitsOfShape_of_finite,
    ``HigherToposTheory.isStableUnderFiniteLimits_of_isPullbackSquare,
    ``HigherToposTheory.ConnectivityAmbient.isNConnective_top_of_isNConnectiveObject,
    ``HigherToposTheory.ConnectivityAmbient.isNConnectiveObject_top_of_isPullbackSquare,
    ``HigherToposTheory.ConnectivityAmbient.isNConnectiveObject_of_iso,
    ``HigherToposTheory.ConnectivityAmbient.isStableUnderFiniteLimits_infinityConnectiveObjects,
    ``HigherToposTheory.infinityConnectiveObjects,
    ``HigherToposTheory.IsInfinityTopos.isStableUnderFiniteLimits_infinityConnectiveObjects,
    ``HigherToposTheory.IsInfinityTopos.isEffectiveEpimorphism_of_isNConnectiveObject]
