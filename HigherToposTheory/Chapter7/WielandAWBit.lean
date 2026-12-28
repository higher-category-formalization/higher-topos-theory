module

public import HigherToposTheory.Chapter7.WielandBitLift
public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-! # Bit lifts and closedness of the ordinary simplicial cup product -/

public section

open CategoryTheory
open scoped Simplicial
open HigherToposTheory.SimplicialEilenbergMacLane HigherToposTheory.SimplicialSteenrod

namespace HigherToposTheory.WielandTower

variable {p q : ℕ} {m : SimplexCategory}
    (a : (⦋p⦌ ⟶ m) → ZMod 2) (b : (⦋q⦌ ⟶ m) → ZMod 2)

/-- The ordinary cup product of mod-two cocycles is closed. -/
lemma cupZero_closed (ha : cobdry a = 0) (hb : cobdry b = 0) :
    cobdry (cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl a b) = 0 := by
  rw [cobdry_cupKFun_zero, ha, hb, cupKFun_zero_left, cupKFun_zero_right, add_zero]

end HigherToposTheory.WielandTower
