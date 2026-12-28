module

public import HigherToposTheory.Chapter7.WielandBitLift
public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import HigherToposTheory.Chapter7.WielandHalfProduct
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

/-- Lifting the ordinary cup product gives the integral Alexander–Whitney
product of the two bit lifts, even before imposing closedness. -/
lemma bitLift_cupZero :
    bitLift (cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl a b) =
      fun α ↦ bitLift a (frontFace p q ≫ α) * bitLift b (backFace p q ≫ α) := by
  funext α
  simp only [bitLift, cupKFun_zero_eq_awCup, bitLift_mul]

end HigherToposTheory.WielandTower
