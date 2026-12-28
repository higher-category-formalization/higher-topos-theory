module

import HigherToposTheory.Chapter7.CyclicNerveCohomology
import HigherToposTheory.Chapter7.WielandCylinderRestriction
import all HigherToposTheory.Chapter7.WielandStageCoordinates
import all HigherToposTheory.Chapter7.WielandResolutionTower

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open ClassifyingSteenrod SimplicialEilenbergMacLane

variable (M : UnstableModule) (s t : ℕ)
local notation "u" => (s + t)
local notation "D" => generatorDegree M (s + 1) (s + t)

-- Even the zero label at degree u + 1 can carry the nonzero cyclic class.
-- This pointed map is not assumed to arise from a geometric stage.
private theorem cyclic_nonadditive :
    ∃ (p : B2 ⟶ gem D) (hp : p.app _ b2 = gemPoint _),
      ¬ StageCompatible M s t b2 p hp := by
  let f : ∀ n, B2 ⟶ EM n
    | 1 => barCocycle2 1
    | n => emZero n
  have hf : ∀ n, (f n).app _ b2 = zeroVertex (ZMod 2) n := by
    rintro (_ | _ | n) <;> rfl
  let p := gemLift D (fun i => f (D i))
  have hp : p.app _ b2 = gemPoint _ := funext fun i => hf (D i)
  refine ⟨p, hp, ?_⟩
  intro ha
  have hz := ha.1 (u + 1) 0 0
  rw [zero_add] at hz
  have hzero := add_left_cancel ((add_zero _).trans hz)
  have hv := congrFun hzero (Nat.le_succ u)
  change (0 : PointH b2 (u + 1 - u)) =
    pointRep b2 (f (u + 1 - u)) (hf _) at hv
  rw [Nat.add_sub_cancel_left] at hv
  apply barCocycle2_class_ne_zero 1
  exact (congrArg (forgetPoint b2 _) hv.symm).trans (map_zero (forgetPointLinear b2 _))

-- The test differential is itself pointed non-null, as witnessed by its
-- evaluation on the cyclic nerve.
private theorem cyclic_non_null :
    ∃ (p : B2 ⟶ gem D) (q : gem D ⟶ gem (generatorDegree M (s + 2) u)),
      p.app _ b2 = gemPoint _ ∧
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) u
        (kernelVectors M (s + 1)) q ∧
      ¬ RelCylinder (.ofSimplex b2) (p ≫ q) (SSet.const (gemPoint _)) ∧
      ¬ RelCylinder (.ofSimplex (gemPoint D)) q (SSet.const (gemPoint _)) := by
  obtain ⟨p, hp, h⟩ := cyclic_nonadditive M s t
  obtain ⟨q, _, hq, _, _, he⟩ := exists_stage_test M s t b2 p hp
  have hn := mt he.mp h
  refine ⟨p, q, hp, hq, hn, ?_⟩
  intro hnull
  apply hn
  simpa using hnull.precomp_pointed (.ofSimplex b2) p
    (by rw [Subcomplex.ofSimplex_ι, const_comp, hp])

end HigherToposTheory.WielandTower
