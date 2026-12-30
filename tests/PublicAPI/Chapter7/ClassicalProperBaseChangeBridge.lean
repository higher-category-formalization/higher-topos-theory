module

import HigherToposTheory

open HigherToposTheory

-- ClassicalProperBaseChangeBridge (HTT Remark 7.3.1.19)
example : List Lean.Name :=
  [ ``ClassicalProperBaseChangeBridge.restrictAdjunction
  , ``ClassicalProperBaseChangeBridge.isLeftAdjointable_fullSubcategory
  , ``ClassicalProperBaseChangeBridge.pushPullNatIso
  , ``ClassicalProperBaseChangeBridge.pushPullObjIso
  , ``ClassicalProperBaseChangeBridge.pushPullObjIso_naturality
  , ``ClassicalProperBaseChangeBridge.isFinal_inverseImage
  , ``ClassicalProperBaseChangeBridge.isFinal_pushforward
  , ``ClassicalProperBaseChangeBridge.isTruncatedObject_inverseImage
  , ``ClassicalProperBaseChangeBridge.isTruncatedObject_pushforward
  , ``ClassicalProperBaseChangeBridge.isNConnective_inverseImage
  , ``ClassicalProperBaseChangeBridge.isNConnectiveObject_inverseImage
  , ``ClassicalProperBaseChangeBridge.isEilenbergMacLaneObject_inverseImage_arrow
  , ``ClassicalProperBaseChangeBridge.isEilenbergMacLaneObject_inverseImage
  , ``ClassicalProperBaseChangeBridge.eilenbergMacLaneInverseImage
  , ``ClassicalProperBaseChangeBridge.isLeftAdjointable_truncatedObjects
  , ``ClassicalProperBaseChangeBridge.eilenbergMacLane_baseChange
  , ``ClassicalProperBaseChangeBridge.hom_baseChange_equiv
  , ``ClassicalProperBaseChangeBridge.globalSections_cohomology_baseChange_equiv
  , ``ClassicalProperBaseChangeBridge.homotopySheaf_inverseImage_baseChange
  , ``ClassicalProperBaseChangeBridge.PullbackSpace
  , ``ClassicalProperBaseChangeBridge.pullbackFst
  , ``ClassicalProperBaseChangeBridge.pullbackSnd
  , ``ClassicalProperBaseChangeBridge.isClosed_pullbackSpace
  , ``ClassicalProperBaseChangeBridge.locallyCompactSpace_pullbackSpace
  , ``ClassicalProperBaseChangeBridge.isProperMap_pullbackFst
  , ``ClassicalProperBaseChangeBridge.isProperMap_of_isPullback_topCat
  , ``ClassicalProperBaseChangeBridge.t2Space_of_isPullback_topCat
  , ``ClassicalProperBaseChangeBridge.locallyCompactSpace_of_isPullback_topCat
  , ``ClassicalProperBaseChangeBridge.topological_truncatedObjects_baseChange
  , ``ClassicalProperBaseChangeBridge.topological_eilenbergMacLane_baseChange
  , ``ClassicalProperBaseChangeBridge.topological_cohomology_baseChange_equiv
  , ``ClassicalProperBaseChangeBridge.closedEmbedding_fullSubcategory_baseChange
  , ``ClassicalProperBaseChangeBridge.closedEmbedding_eilenbergMacLane_baseChange
  , ``ClassicalProperBaseChangeBridge.closedEmbedding_cohomology_baseChange_equiv
  , ``ClassicalProperBaseChangeBridge.pointInclusion
  , ``ClassicalProperBaseChangeBridge.fiberInclusion
  , ``ClassicalProperBaseChangeBridge.fiberToPoint
  , ``ClassicalProperBaseChangeBridge.pointFiber_eilenbergMacLane_stalk_formula
  , ``ClassicalProperBaseChangeBridge.pointFiber_cohomology_stalk_equiv
  ]
