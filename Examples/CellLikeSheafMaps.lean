module

import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.CoveringDimensionSpheres

/-!
# Sheaves on a square and on an interval

Let `I` be the unit interval. The projection `I × I ⟶ I` has fibres of trivial shape, so the inverse
image of sheaves of spaces along it is fully faithful, and it induces equivalences on sections over
the preimages of all open subsets. The square has trivial shape. The inclusion of the point `0` in
`I` has one empty fibre for every other point, and here the inverse image is not fully faithful.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval

namespace Examples.CellLikeSheafMaps

/-- The projection of the square, on the copies of the spaces in the next universe. -/
abbrev squareProjection : C(ULift.{1} (I × I), ULift.{1} I) :=
  uliftContinuousMap (.fst : C(I × I, I))

theorem isFullyFaithful_sheafPullback_squareProjection :
    SimplicialMap.IsFullyFaithful (sheafPullback squareProjection) :=
  isFullyFaithful_sheafPullback_fst hasCoveringDimLE_one_unitInterval
    hasTrivialSheafShape_unitInterval

-- The square is not covered by `hasTrivialSheafShape_of_convex` without a bound for its dimension.
example : HasTrivialSheafShape (ULift.{1} (I × I)) :=
  (hasTrivialSheafShape_iff_of_isFullyFaithful
    isFullyFaithful_sheafPullback_squareProjection).2 hasTrivialSheafShape_unitInterval

-- For every sheaf `F` on `I`, the sections over `V` are the sections of the inverse image over the
-- strip `V × I`.
example (η : AdjunctionUnitTransformation (sheafPullback squareProjection)
    (sheafDirectImage squareProjection spaces.{0})) (hη : η.IsUnit)
    (F : (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1}) _⦋0⦌) (V : Opens (ULift.{1} I)) :
    IsIso (homMk ((η.component F).map (sheafEvaluation spaces.{0} V))) :=
  isIso_unit_map_sheafEvaluation isFullyFaithful_sheafPullback_squareProjection η hη F V

/-- The inclusion of the point `0` in the unit interval. -/
def zeroInclusion : C(PUnit.{1}, I) := ⟨fun _ ↦ 0, continuous_const⟩

-- All nonempty fibres of `zeroInclusion` are points, but the empty fibres have nontrivial shape.
example : ¬ SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap zeroInclusion)) := by
  intro h
  obtain ⟨_, hx⟩ := surjective_of_isFullyFaithful_sheafPullback
    zeroInclusion.continuous.isProperMap h 1
  exact zero_ne_one hx

end Examples.CellLikeSheafMaps
