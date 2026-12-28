module

public import HigherToposTheory.Chapter7.WielandBitLift
public import HigherToposTheory.Chapter7.WielandIntCobdry

/-!
# The integral connecting cocycle for the first Steenrod square
-/

public section

open CategoryTheory
open scoped Simplicial
open HigherToposTheory.SimplicialEilenbergMacLane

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

end HigherToposTheory.WielandTower
