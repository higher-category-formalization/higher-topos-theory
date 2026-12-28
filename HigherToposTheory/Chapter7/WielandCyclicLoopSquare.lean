module

public import HigherToposTheory.Chapter7.WielandCyclicSquare
public import HigherToposTheory.Chapter7.WielandLoopTransport
public import HigherToposTheory.Chapter7.WielandSquareCylinder

/-!
# Steenrod squares on shifted loop representatives

The coordinate formula for loops uses the degree of the endpoint cocycle.
In degree zero the cylinder is constant, even though the target of the
square may have positive degree.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

/-- Applying a square to a loop has the binomial coefficient one degree lower.
The comparison is stationary on the two ends and on the path over the basepoint. -/
theorem cyclicLoopCoordinate_steenrodSq (i n : ℕ)
    (a : {z : ZMod 2 // n - 1 = 0 → z = 0})
    (b : {z : ZMod 2 // n + i - 1 = 0 → z = 0})
    (h : b.val = (Nat.choose (n - 1) i : ZMod 2) * a.val) :
    RelCylinder (loopSides b2) (cyclicLoopCoordinate n a ≫ steenrodSq i n)
      (cyclicLoopCoordinate (n + i) b) := by
  cases n with
  | zero =>
    have hb : b = ⟨0, fun _ => rfl⟩ := Subtype.ext (by rw [h, a.property rfl, mul_zero])
    rw [hb, cyclicLoopCoordinate_zero]
    change RelCylinder _ (SSet.const _ ≫ _) (SSet.const _)
    rw [SSet.const_comp, steenrodSq_point]
    exact RelCylinder.refl _ _
  | succ n =>
    let b' : {z : ZMod 2 // n + i = 0 → z = 0} :=
      ⟨b.val, fun e => b.property (by omega)⟩
    have ht : n + 1 + i = n + i + 1 := by omega
    have hc := loopCoboundary_shiftedSq i b2 (realizeCoefficient n a)
      (realizeCoefficient_point n a)
    rw [realizeCoefficient_steenrodSq i n a b' h] at hc
    apply (relCylinder_eqToHom_iff ht _ _).mp
    rw [cyclicLoopCoordinate_eqToHom ht b b' rfl, Category.assoc]
    exact hc

end HigherToposTheory.WielandTower
