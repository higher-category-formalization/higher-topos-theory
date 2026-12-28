module

public import HigherToposTheory.Chapter7.WielandSixLeft
public import HigherToposTheory.Chapter7.WielandSixMiddle
public import HigherToposTheory.Chapter7.WielandSixOuter
public import HigherToposTheory.Chapter7.WielandSixRight
public import HigherToposTheory.Chapter7.WielandSixTransfer

/-!
# The differential of the nested cuts
-/

public section

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis CategoryTheory CategoryTheory.Limits SSet

/-- On a positive-dimensional simplex the intermediate differential occurs
twice, leaving the two orientations of each of the three cuts. -/
theorem six_succ : SixSucc := by
  intro n k s t h z x y m j β
  change outFace k s t h z x y β + inFaces k s t h z x y β =
    outerPair k s t h z x y β + (leftPair k s t h z x y β + rightPair k s t h z x y β)
  rw [← left_eq, ← right_eq, add_comm (outerPair ..), ← middle_eq, ← outer_eq,
    add_assoc (outFace ..), ← add_assoc (midFace ..), ZModModule.add_self, zero_add]

/-- The nested natural operations satisfy the six-face boundary formula. -/
theorem nested_faces : ShuffleWeight.Sum.Faces fourNested :=
  fourFaces six_succ

end HigherToposTheory.WielandTower.FourOp.Specialize
