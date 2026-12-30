module

import HigherToposTheory

/-!
# Public API checks for `HigherToposTheory.Chapter7.CellLikeANRHaver`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.CellLikeANRHaver.isShapeEquivalence_restrictPreimage_of_isFullyFaithful
  , ``HigherToposTheory.CellLikeANRHaver.isShapeEquivalence_restrictPreimage_of_hypercomplete_of_hasTrivialSheafShape_fibre
  , ``HigherToposTheory.CellLikeANRHaver.isShapeEquivalence_restrictPreimage_of_hasCoveringDimLE
  , ``HigherToposTheory.CellLikeANRHaver.isHomotopyEquivalence_restrictPreimage_of_hasCoveringDimLE_of_cwHomotopyType
  , ``HigherToposTheory.CellLikeANRHaver.restrictsToHomotopyEquivalences_of_hasCoveringDimLE
  , ``HigherToposTheory.CellLikeANRHaver.isShapeEquivalence_toPUnit_of_hasTrivialSheafShape
  , ``HigherToposTheory.CellLikeANRHaver.nullHomotopic_of_hasTrivialSheafShape_kan
  , ``HigherToposTheory.CellLikeANRHaver.nullHomotopic_of_hasTrivialSheafShape_realization
  , ``HigherToposTheory.CellLikeANRHaver.nullHomotopic_of_hasTrivialSheafShape_of_homotopyDominated
  , ``HigherToposTheory.CellLikeANRHaver.NullHomotopicIn
  , ``HigherToposTheory.CellLikeANRHaver.IsUVInfinity
  , ``HigherToposTheory.CellLikeANRHaver.IsUVInfinityMap
  , ``HigherToposTheory.CellLikeANRHaver.HomotopyLimitedBy
  , ``HigherToposTheory.CellLikeANRHaver.IsFineHomotopyEquivalence
  , ``HigherToposTheory.CellLikeANRHaver.isHomotopyEquivalence_of_isFineHomotopyEquivalence
  , ``HigherToposTheory.CellLikeANRHaver.HaverClosedUVInfinityHomotopyEquivalence
  , ``HigherToposTheory.CellLikeANRHaver.isHomotopyEquivalence_of_clopen_partition ]
