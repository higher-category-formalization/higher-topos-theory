module

public import HigherToposTheory.Chapter7.WielandCochainInterpolate
public import HigherToposTheory.Chapter7.WielandLoopCoboundary
public import HigherToposTheory.Chapter7.WielandRelativeSides
public import HigherToposTheory.Chapter7.WielandSquareTransgression

/-!
# Steenrod squares on relative loop representatives

For a second suspension the fixed subcomplex includes the sides of the first
cylinder. Both cochain paths are stationary over this entire subcomplex, so
interpolation preserves those sides as well as the two new endpoints.
-/

@[expose] public section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Taking a shifted square commutes with the loop coboundary up to a homotopy
fixing both ends and the cylinder over the vanishing locus supplied by `hc`. -/
theorem relative_loopCoboundary_shiftedSq {X : SSet.{0}} {n : ℕ} (i : ℕ)
    (A : X.Subcomplex) (c : X ⟶ EM n) (hc : A.ι ≫ c = emZero n) :
    RelCylinder (relativeSides A) (loopCoboundary c ≫ shiftedSq i n)
      (loopCoboundary (c ≫ steenrodSq i n)) := by
  unfold loopCoboundary
  rw [Category.assoc, ← sqPrimitive_coboundary, ← Category.assoc]
  apply RelCylinder.postcomp
  apply relCylinder_cochains
  rw [Category.assoc c, ← cocycles_ι_sqPrimitive, ← Category.assoc c]
  refine (relativeSides_eq_iff A _ _).2 ⟨?_, ?_, ?_⟩
  · rw [ι₀_coPath_assoc, coZero_sqPrimitive, ι₀_coPath]
  · rw [ι₁_coPath_assoc, ι₁_coPath]
  · have hz : A.ι ≫ c ≫ (cocycles (ZMod 2) n).ι = coZero n := by
      rw [← Category.assoc, hc]
      rfl
    rw [← Category.assoc, coPath_stationary _ _ hz, coZero_sqPrimitive]
    exact (coPath_stationary A.ι _ (by rw [← Category.assoc, hz, coZero_sqPrimitive])).symm

end HigherToposTheory.WielandTower
