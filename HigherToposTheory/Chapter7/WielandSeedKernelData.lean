module

public import HigherToposTheory.Chapter7.WielandStartTowerCompared
public import HigherToposTheory.Chapter7.WielandShiftedPullback

/-!
# The evaluated initial stage of the Wieland tower

For HTT Warning 7.2.2.31, retain the identity evaluation on the zeroth
product together with the seed whose first differential it realizes.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedKernel

open WielandUnstableSquares WielandUnstableSquares.TensorResolution StartTower JointTower

variable {Z : SSet.{0}} (z : Z _⦋0⦌)

local notation "M" => input z 0
local notation "d" => coverDegrees M 0
local notation "y" => gemPoint (fun i => d i - 0)
local notation "F" => generatorDegree M 1 0

/-- An unshifted seed with the evaluation that reads its differential on kernel vectors. -/
structure Evaluated where
  R : Seed z 0
  A : PointEvaluation y d 0
  reads : ReadsPoint y d 0 (𝟙 _) rfl A
  coordinates : ∀ i : Σ k, (syzygy M 1).grade k, ∀ h : 0 ≤ i.1,
    cast (congrArg (PointH y) (generatorDegree_apply M 1 0 i))
      (pointRep y (R.q ≫ gemProjection F i) (congrArg ((gemProjection F i).app _) R.hq.point)) =
      A.map i.1 (kernelVectors M 0 i) h

/-- Evaluated free classes exhaust the image of pullback along the first fiber projection. -/
def Evaluated.Generated {z : Z _⦋0⦌} (E : Evaluated z) : Prop :=
  let p := shiftedPullback (projection E.R.stage) 0 (pointedSquares_adem _) (pointedSquares_adem _)
  ∀ k u, ∃ a, p.map k (E.A.map k a) = p.map k u

end HigherToposTheory.WielandTower.SeedKernel
