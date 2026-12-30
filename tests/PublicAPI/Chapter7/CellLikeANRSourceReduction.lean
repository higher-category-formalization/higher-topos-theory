module

import HigherToposTheory

/-!
# Public API checks for `HigherToposTheory.Chapter7.CellLikeANRSourceReduction`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.CellLikeANRSourceReduction.isUVInfinity_of_hasTrivialSheafShape
  , ``HigherToposTheory.CellLikeANRSourceReduction.isUVInfinityMap_of_hasTrivialSheafShape_fibre
  , ``HigherToposTheory.CellLikeANRSourceReduction.isProperMap_restrictPreimage
  , ``HigherToposTheory.CellLikeANRSourceReduction.hasTrivialSheafShape_fibre_restrictPreimage
  , ``HigherToposTheory.CellLikeANRSourceReduction.cellLikeRestrictionHomotopyEquivalence_of_haver
  , ``HigherToposTheory.CellLikeANRSourceReduction.cellLike_tfae_of_openSubsetsHaveCWHomotopyType_and_haver ]
