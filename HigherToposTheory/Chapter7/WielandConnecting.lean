module

public import HigherToposTheory.Chapter7.WielandBitLift
public import HigherToposTheory.Chapter7.WielandIntCobdry
public import HigherToposTheory.Chapter7.WielandOneFaces
public import HigherToposTheory.Chapter7.WielandPairIdentity
import all HigherToposTheory.Chapter7.WielandHalf

/-!
# The integral connecting cocycle for the first Steenrod square
-/

public section

open CategoryTheory
open scoped Simplicial
open HigherToposTheory.SimplicialEilenbergMacLane HigherToposTheory.SimplicialSteenrod

namespace HigherToposTheory.WielandTower

/-- The coboundary of a cocycle's bit lift is even. -/
private lemma bitLift_even {n : ℕ} {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2)
    (h : cobdry c = 0) (β : ⦋n + 1⦌ ⟶ m) : ((cobdry (bitLift c) β : ℤ) : ZMod 2) = 0 := by
  rw [← cobdry_intCast]
  simpa only [bitLift, Int.cast_natCast, ZMod.natCast_zmod_val] using
    (show cobdry c β = 0 from congrFun h β)

/-- The halved integral coboundary of a mod-two cocycle is an integral cocycle. -/
theorem halfLift_closed (n : ℕ) {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2)
    (h : cobdry c = 0) : cobdry (halfLift c) = 0 :=
  cobdry_half_closed (bitLift c) (bitLift_even c h)

/-- The first square of an integral cochain reduced modulo two, with the
coboundary correction for the choice of lift. -/
theorem sqOne_int (n : ℕ) {m : SimplexCategory} (v : (⦋n⦌ ⟶ m) → ℤ)
    (h : ∀ β, ((cobdry v β : ℤ) : ZMod 2) = 0) :
    steenrodSqFun 1 n (fun x => (v x : ZMod 2)) =
      fun β => halfBit (cobdry v β) + cobdry (fun x => halfBit (v x)) β := by
  funext β
  rw [sqOne_faces, sameParityPairs_int (fun i => v (SimplexCategory.δ i ≫ β)) (h β)]
  exact congrArg (halfBit (cobdry v β) + ·)
    (alt_mod_two (fun i => halfBit (v (SimplexCategory.δ i ≫ β)))).symm

/-- For the bit lift the correction vanishes, so the first square agrees
on cochains with the reduction of the integral connecting cocycle. -/
theorem sqOne_bit (n : ℕ) {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2)
    (h : cobdry c = 0) :
    steenrodSqFun 1 n c = fun β => (halfLift c β : ZMod 2) := by
  change steenrodSqFun 1 n c = fun β => halfBit (cobdry (bitLift c) β)
  simpa only [bitLift, Int.cast_natCast, ZMod.natCast_zmod_val, halfBit_val, cobdry,
    smul_zero, Finset.sum_const_zero, add_zero] using sqOne_int n (bitLift c) (bitLift_even c h)

end HigherToposTheory.WielandTower
