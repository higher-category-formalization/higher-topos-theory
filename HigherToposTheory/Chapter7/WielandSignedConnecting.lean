module

public import HigherToposTheory.Chapter7.WielandConnecting
public import HigherToposTheory.Chapter7.WielandSignedReduction
import HigherToposTheory.Chapter7.WielandCupSelfDifferential
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod SimplicialEilenbergMacLane

/-- The first square of a self cup is represented by the halved coboundary of
its signed integral lift, with the correction for the choice of lift. -/
theorem signed_connecting {n k N : ℕ} (h : n + n = N + k) (hle : k ≤ n)
    {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2) (hc : cobdry c = 0) :
    steenrodSqFun 1 N (cupKFun h c c) =
      fun β => halfBit (cobdry (signedCup h (bitLift c) (bitLift c)) β) +
        cobdry (fun x => halfBit (signedCup h (bitLift c) (bitLift c) x)) β := by
  -- Write n = k + b as in the application to Sq¹ Sqᵇ.
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hcast : (fun x => (signedCup h (bitLift c) (bitLift c) x : ZMod 2)) =
      cupKFun h c c := by
    funext x
    simp only [signedCup_mod_two, bitLift, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hcast, sqOne_int]
  intro β
  rw [← cobdry_intCast, hcast, cobdry_cup_self, hc, cupKFun_zero_left,
    cupKFun_zero_right, add_zero]
  rfl

end HigherToposTheory.WielandTower
