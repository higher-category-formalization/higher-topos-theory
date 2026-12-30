module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.isInitialLocalizedObj,
  ``HigherToposTheory.isInitial_toSimplicialGeometricHomotopyCategory_of_not_nonempty,
  ``HigherToposTheory.nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_of_isHomotopyTruncated_neg_one,
  ``HigherToposTheory.isIso_of_isHomotopyTruncated_neg_one_of_nonempty_iff,
  ``HigherToposTheory.isIso_homotopyHomPrecompose_of_isTruncatedObject_neg_one,
  ``HigherToposTheory.CechTruncation.baseToApexMap,
  ``HigherToposTheory.CechTruncation.baseToApexEdge,
  ``HigherToposTheory.CechTruncation.yonedaEquiv_symm_baseToApexEdge,
  ``HigherToposTheory.CechTruncation.isIso_homotopyHomPrecompose_baseToApexEdge,
  ``HigherToposTheory.CechTruncation.isIso_homotopyHomPrecompose_baseToApexEdge_overcategoryVertex,
  ``HigherToposTheory.CechTruncation.isLocalizationMorphism_baseToApexEdge_of_isCechNerveOf,
  ``HigherToposTheory.CechTruncation.isLocalizationMorphism_baseToApexMap_of_isCechNerveOf
]
