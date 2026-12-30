module

import HigherToposTheory

/-!
# Root Public API export check for `HigherToposTheory.Chapter7.ClassicalProperBaseChangeUnconditional`
-/

open HigherToposTheory.ClassicalProperBaseChangeUnconditional

example : List Lean.Name :=
  [ ``unconditional_truncatedObjects_baseChange_small
  , ``unconditional_eilenbergMacLane_baseChange_small
  , ``unconditional_cohomology_baseChange_equiv_small
  , ``unconditional_homotopySheaf_inverseImage_baseChange_small
  , ``unconditional_truncatedObjects_baseChange
  , ``unconditional_eilenbergMacLane_baseChange
  , ``unconditional_cohomology_baseChange_equiv
  , ``unconditional_pullbackSpace_eilenbergMacLane_baseChange
  , ``unconditional_pullbackSpace_cohomology_baseChange_equiv
  , ``instQuasicategory_leftExactFunctors
  , ``isLeftExact_of_pointwise_limitDiagram
  , ``preservesCoveringSieveLimits_leftExactFunctors_ι
  , ``isSheaf_leftExactFunctors_iff
  , ``leftExactPostcompose
  , ``leftExactPostcompose_ι
  , ``leftExactPostcompose_comp
  , ``isLeftExact_sheafDirectImage
  , ``sheafLeftExactCurryHom
  , ``sheafLeftExactCurryHom_ι
  , ``sheafLeftExactUncurryHom
  , ``sheafLeftExactUncurryHom_ι
  , ``sheafLeftExactCurryingIso
  , ``sheafDirectImage_sheafLeftExactCurryingIso
  , ``isQuasicategoryLeftAdjoint_leftExactPostcompose
  , ``evalAtVertex_pushPullTransform_leftExactPostcompose
  , ``isLeftAdjointableSquare_leftExactPostcompose
  , ``isLeftAdjointableSquare_of_categoricalEquivalence_cube
  , ``sheafPostcomposeOfEquiv
  , ``categoricalEquivalences_sheafPostcomposeOfEquiv
  , ``sheafDirectImage_sheafPostcomposeOfEquiv
  , ``isLeftAdjointableSquare_sheafDirectImage_of_categoricalEquivalence
  , ``admitsFiniteColimits_op_ulift_op_of_isKappaClosed_aleph0
  , ``indObjects_aleph0_eq_leftExactFunctors
  , ``exists_leftExactFunctors_equivalence_of_isCompactlyGenerated
  , ``isLeftAdjointableSquare_sheafDirectImage_leftExactFunctors_spaces_of_t35Space_small
  , ``isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_t35Space_small
  , ``isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback_t35Space_small
  , ``isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback
  , ``isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isUniversallyClosed
  , ``isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_pullbackSpace
  , ``compactlyGenerated_fullSubcategory_baseChange_of_t35Space_small
  ]
