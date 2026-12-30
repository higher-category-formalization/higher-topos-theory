module

import HigherToposTheory

/-!
# Public API checks for `HigherToposTheory.Chapter7.CellLikeWarningBridge`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_comp
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_of_equivalence
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_ofIso
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_id
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_iff_of_areHomotopic
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_of_pullback
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_sheafGeometricMorphism_id
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_sheafGeometricMorphism_of_homeomorph
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_sheafGeometricMorphism_comp
  , ``HigherToposTheory.CellLikeWarningBridge.isProperGeometricMorphism_of_compactHausdorff
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_iff_hasFullyFaithfulInverseImage_of_compactHausdorff
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_iff_isToposCellLikeMap_of_compactHausdorff
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_tfae_locallyCompact_anr
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_iff_hasFiberwiseTrivialShape_compact_anr
  , ``HigherToposTheory.CellLikeWarningBridge.isToposCellLike_iff_hasFiberwiseTrivialShape_of_compactHausdorff_finiteDim
  , ``HigherToposTheory.CellLikeWarningBridge.not_hasCoveringDimLE_of_compactHausdorff_separation
  , ``HigherToposTheory.CellLikeWarningBridge.not_both_anr_of_proper_locallyCompact_separation
  , ``HigherToposTheory.CellLikeWarningBridge.not_both_anr_of_compactHausdorff_separation
  , ``HigherToposTheory.CellLikeWarningBridge.hasTrivialShape_of_forall_surjective_unit_spacesπ₀
  , ``HigherToposTheory.CellLikeWarningBridge.hasTrivialSheafShape_of_forall_surjective_mapπ₀_pre
  , ``HigherToposTheory.CellLikeWarningBridge.hasTrivialSheafShape_of_forall_bijective_mapπ₀_pre
  , ``HigherToposTheory.CellLikeWarningBridge.hasTrivialSheafShape_of_forall_nullHomotopic
  , ``HigherToposTheory.CellLikeWarningBridge.hasTrivialSheafShape_iff_forall_nullHomotopic
  , ``HigherToposTheory.CellLikeWarningBridge.not_isShapeEquivalence_of_not_factors_up_to_homotopy
  , ``HigherToposTheory.CellLikeWarningBridge.not_hasFullyFaithfulInverseImage_of_not_factors_up_to_homotopy
  , ``HigherToposTheory.CellLikeWarningBridge.not_isToposCellLike_of_not_factors_up_to_homotopy
  , ``HigherToposTheory.CellLikeWarningBridge.not_isToposCellLike_of_contractible_target_nonNullHomotopic
  , ``HigherToposTheory.CellLikeWarningBridge.not_isToposCellLike_of_contractible_target_nonNullHomotopic_homotopyEquiv_kan
  , ``HigherToposTheory.CellLikeWarningBridge.not_isToposCellLike_of_contractible_target_nonNullHomotopic_realization
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput.isProperMap
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput.isProperGeometricMorphism
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput.hasFiberwiseTrivialShape
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput.not_isShapeEquivalence
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput.not_hasFullyFaithfulInverseImage
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput.not_isToposCellLikeMap
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput.not_isToposCellLike
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput.not_hasCoveringDimLE
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput.not_both_anr
  , ``HigherToposTheory.CellLikeWarningBridge.SakaiCompactMetricSeparationInput.separation_conclusions ]
