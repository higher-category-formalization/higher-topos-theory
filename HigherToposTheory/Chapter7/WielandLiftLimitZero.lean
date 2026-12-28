module

public import HigherToposTheory.Chapter7.WielandLiftLimitData

/-!
# Simultaneous lifts from vanishing relation values

For the tower in HTT Warning 7.2.2.31, the zero morphism on the free cover
works as soon as the individual relation values vanish.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftLimit

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open ActualRange AdditiveAttachment

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule)

local notation "v" => fiberPoint f x y hf
local notation "B" => shiftedModule (pointedSquares v) (t + 1) (pointedSquares_adem v)
local notation "d" => (fun j : Σ k, M.grade k => Sigma.fst j)

/-- The same zero lift works for all relations, including those at the cutoff. -/
theorem lifts_of_relations_zero (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k)
    (h : ∀ k z, ∀ e : t + 1 ≤ k,
      (freeLift d B (fun j => V j.1 j.2)).map k ((kerIn (coverMap M)).map k z) e = 0) :
    Lifts f x y hf t M V := by
  refine ⟨⟨fun _ => 0, by intros; simp⟩, fun k z => ?_⟩
  rw [LinearMap.zero_apply, map_zero]
  funext e
  exact (h k z e).symm

/-- If the projection kills all visible classes, the individual range test
already gives a simultaneous lift for every tested family. -/
theorem canLift_of_range_eq_bot
    (h : ∀ k, t + 1 ≤ k → LinearMap.range (basePull f x y hf (k - (t + 1))) = ⊥) :
    CanLift f x y hf t M := by
  intro _ _ _ V _ _ _ hr
  apply lifts_of_relations_zero f x y hf t M V
  intro k z e
  have hz := hr k z e
  rw [h k e] at hz
  exact hz

end HigherToposTheory.WielandTower.LiftLimit
