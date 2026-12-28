module

public import HigherToposTheory.Chapter7.WielandCochainInterpolate
public import HigherToposTheory.Chapter7.WielandLoopCoboundary
public import HigherToposTheory.Chapter7.WielandSquareTransgression

/-!
# Steenrod squares on pointed loop representatives

Apply the square primitive to the path from zero to a cocycle. This path
and the canonical path to the squared cocycle agree at both ends and over
the basepoint. Interpolating before taking coboundaries fixes all three sides.
-/

@[expose] public section

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The shifted square of a pointed loop agrees with the loop of the square
up to a homotopy relative to the loop sides. -/
theorem loopCoboundary_shiftedSq {X : SSet.{0}} {n : ℕ} (i : ℕ) (x : X _⦋0⦌) (c : X ⟶ EM n)
    (hc : c.app _ x = zeroVertex (ZMod 2) n) :
    RelCylinder (loopSides x) (loopCoboundary c ≫ shiftedSq i n)
      (loopCoboundary (c ≫ steenrodSq i n)) := by
  unfold loopCoboundary
  rw [Category.assoc, ← sqPrimitive_coboundary, ← Category.assoc]
  apply RelCylinder.postcomp
  apply relCylinder_cochains
  rw [Category.assoc c, ← cocycles_ι_sqPrimitive, ← Category.assoc c]
  refine (loopSides_eq_iff x _ _).2 ⟨?_, ?_, ?_⟩
  · rw [ι₀_coPath_assoc, coZero_sqPrimitive, ι₀_coPath]
  · rw [ι₁_coPath_assoc, ι₁_coPath]
  · let I := (Δ[1] : SSet.{0})
    have hz : (SSet.const x : I ⟶ X) ≫ c ≫ (cocycles (ZMod 2) n).ι = coZero n := by
      rw [← Category.assoc, SSet.const_comp, hc]
      rfl
    have hz' := coPath_stationary (SSet.const (X := I) x)
      ((c ≫ (cocycles (ZMod 2) n).ι) ≫ sqPrimitive i n) (by
        rw [← Category.assoc, hz, coZero_sqPrimitive])
    have h := congrArg (· ≫ sqPrimitive i n) (coPath_stationary _ _ hz)
    rw [Category.assoc, coZero_sqPrimitive] at h
    -- Pull both stationary paths back along the diagonal of the parameter square.
    exact congrArg (lift (𝟙 I) (𝟙 I) ≫ ·) (h.trans hz'.symm)

end HigherToposTheory.WielandTower
