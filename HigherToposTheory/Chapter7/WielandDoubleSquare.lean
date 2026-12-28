module

public import HigherToposTheory.Chapter7.WielandCyclicLoopSquare
public import HigherToposTheory.Chapter7.WielandDoubleZero
import HigherToposTheory.Chapter7.WielandDoubleLoopTransport
import HigherToposTheory.Chapter7.WielandRelativeComposition
import HigherToposTheory.Chapter7.WielandRelativeSquare

/-!
# Steenrod squares on double loops

For the first mapping fiber in HTT Warning 7.2.2.31, suspend the cyclic loop
comparison relative to its entire boundary. The resulting cylinder fixes
both pairs of endpoints and the square over the basepoint.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

/-- The square on a double loop uses the binomial coefficient two degrees lower,
including the truncated degrees where the input coefficient must vanish. -/
theorem doubleLoopCoordinate_steenrodSq (i n : ℕ)
    (a : {z : ZMod 2 // n - 1 - 1 = 0 → z = 0})
    (b : {z : ZMod 2 // n + i - 1 - 1 = 0 → z = 0})
    (h : b.val = ((n - 1 - 1).choose i : ZMod 2) * a.val) :
    RelCylinder (relativeSides (loopSides b2))
      (doubleLoopCoordinate n a ≫ steenrodSq i n) (doubleLoopCoordinate (n + i) b) := by
  cases n with
  | zero =>
    have hb : b = ⟨0, fun _ => rfl⟩ := Subtype.ext (by rw [h, a.property rfl, mul_zero])
    rw [hb, doubleLoopCoordinate_zero]
    change RelCylinder _ (SSet.const _ ≫ _) (SSet.const _)
    rw [SSet.const_comp, steenrodSq_point]
    exact RelCylinder.refl _ _
  | succ n =>
    let b' : {z : ZMod 2 // n + i - 1 = 0 → z = 0} :=
      ⟨b.val, fun e => b.property (by omega)⟩
    have ht := Nat.add_right_comm n 1 i
    apply (relCylinder_eqToHom_iff ht _ _).mp
    rw [doubleLoopCoordinate_eqToHom ht b b' rfl, Category.assoc]
    have hc := relative_loopCoboundary_shiftedSq i (loopSides b2) (cyclicLoopCoordinate n a)
      (by
        rw [← comp_emZero (loopSides b2).ι, loopSides_eq_iff]
        exact cyclicLoopCoordinate_loop n a)
    exact hc.trans_kan (cyclicLoopCoordinate_steenrodSq i n a b' h).loopCoboundary_relative

end HigherToposTheory.WielandTower
