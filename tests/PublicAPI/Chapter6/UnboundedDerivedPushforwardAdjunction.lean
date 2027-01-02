module

import HigherToposTheory

/-!
# Root-import public API check for `HigherToposTheory.Chapter6.UnboundedDerivedPushforwardAdjunction`
-/

namespace UnboundedDerivedPushforwardAdjunctionPublicAPITest

example : List Lean.Name :=
  [``HigherToposTheory.UnboundedDerivedProperBaseChange.pullbackPushforwardCounitMap,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.derivedPullbackCounit,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.derivedHomEquiv_of_isKInjective_symm_apply,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.bijective_derivedPullback_map_comp_counit,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.derivedPullbackRepresentableBy,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.rightAdjointObjIsDefined_derivedPullback,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.isLeftAdjoint_derivedPullback,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.derivedPushforward,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.derivedPullbackPushforwardAdjunction,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.derivedPushforwardObjIso,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.derivedPushforwardObjIsoOfQuasiIso,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.not_isIso_derivedBaseChangeMate_derivedPushforward,
   ``HigherToposTheory.UnboundedDerivedProperBaseChange.not_isIso_hilbertCube_derivedBaseChangeMate_derivedPushforward]

end UnboundedDerivedPushforwardAdjunctionPublicAPITest
