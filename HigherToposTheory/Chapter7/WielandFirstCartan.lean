module

public import HigherToposTheory.Chapter7.WielandConnecting
import all HigherToposTheory.Chapter7.WielandConnecting
import HigherToposTheory.Chapter7.WielandAWBit
import HigherToposTheory.Chapter7.WielandAWCast
import HigherToposTheory.Chapter7.WielandAWDifferential
import HigherToposTheory.Chapter7.WielandHalfProduct

/-!
# The first Cartan formula on simplicial cocycles

For the top-degree Adem tests in the Wieland tower (HTT Warning 7.2.2.31),
the formula holds on representatives because the bit lift preserves products.
-/

public section

open CategoryTheory
open scoped Simplicial
open HigherToposTheory.SimplicialEilenbergMacLane HigherToposTheory.SimplicialSteenrod

namespace HigherToposTheory.WielandTower

/-- The first Steenrod square is a derivation of the Alexander–Whitney product
on mod-two cocycles. -/
theorem sqOne_cupZero {p q : ℕ} {m : SimplexCategory}
    (a : (⦋p⦌ ⟶ m) → ZMod 2) (b : (⦋q⦌ ⟶ m) → ZMod 2)
    (ha : cobdry a = 0) (hb : cobdry b = 0) :
    steenrodSqFun 1 (p + q) (cupKFun (p := p) (q := q) (N := p + q) (k := 0) rfl a b) =
      cupKFun (p := p + 1) (q := q) (N := p + q + 1) (k := 0) (by omega) (steenrodSqFun 1 p a) b +
      cupKFun (p := p) (q := q + 1) (N := p + q + 1) (k := 0) rfl a (steenrodSqFun 1 q b) := by
  rw [sqOne_bit (p + q) _ (cupZero_closed a b ha hb), sqOne_bit p a ha, sqOne_bit q b hb]
  funext β
  rw [Pi.add_apply, cupZero_awLeft, cupKFun_zero_eq_awCup]
  change halfBit (cobdry (bitLift _) β) = _
  rw [bitLift_cupZero, aw_differential, halfBit_leibniz _ _ _ _ _
    (bitLift_even a ha _) (bitLift_even b hb _)]
  simp only [bitLift, Int.cast_natCast, ZMod.natCast_zmod_val]
  rfl

end HigherToposTheory.WielandTower
