import HigherToposTheory

open AlgebraicGeometry CategoryTheory
open HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

example : List Lean.Name :=
  [``canonicalAugmentation, ``ActualRelativeHomotopy, ``relativeSetoid, ``ClassicalCover,
    ``classicalStages, ``ClassicalStage, ``classicalHomotopy, ``ClassicalIndex, ``classicalClass,
    ``classicalClass_map_eq_iff_relative, ``OriginalIndex, ``classicalComparison,
    ``classicalComparison_initial, ``classicalComparison_op_final]

universe u

example (X : Scheme.{u}) [IsLocallyNoetherian X] : (classicalComparison X).Initial :=
  classicalComparison_initial X

example (X : Scheme.{u}) [IsLocallyNoetherian X] : (classicalComparison X).op.Final :=
  classicalComparison_op_final X
