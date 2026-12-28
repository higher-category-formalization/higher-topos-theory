module

public import HigherToposTheory.Chapter7.WielandCochainSumBoundary
public import HigherToposTheory.Chapter7.WielandEMTranslate
public import HigherToposTheory.Chapter7.WielandRelativePrimitive

/-!
# Reflection of relative homotopies by coboundary loops

For the desuspension step in HTT Warning 7.2.2.31, the fixed subcomplex
can itself consist of the sides of a previous loop.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A homotopy of coboundary loops fixing the ends and the cylinder over
`A` descends to a homotopy of the original cocycles relative to `A`. -/
theorem relCylinder_of_relative_loopCoboundary {X : SSet.{0}} {m : ℕ} (A : X.Subcomplex)
    (a b : X ⟶ EM m) (ha : A.ι ≫ a = emZero m) (hb : A.ι ≫ b = emZero m)
    (h : RelCylinder (relativeSides A) (loopCoboundary a) (loopCoboundary b)) :
    RelCylinder A a b := by
  obtain ⟨v, hv, h₀, h₁, hA⟩ := exists_coPath_lift_subcomplex A a b ha h
  -- The two lifts of the same loop sum to a path of cocycles.
  obtain ⟨H, hH⟩ := exists_cycle_of_same_boundary v
    (coPath (b ≫ (cocycles (ZMod 2) m).ι)) hv
  apply relCylinder_iff_emZero_emAdd.mpr
  refine ⟨H, ?_, ?_, ?_⟩
  · apply (cancel_mono (cocycles (ZMod 2) m).ι).mp
    rw [Category.assoc, hH, comp_coSum, h₀, ι₀_coPath, coSum_self]
    rfl
  · apply (cancel_mono (cocycles (ZMod 2) m).ι).mp
    rw [Category.assoc, hH, comp_coSum, h₁, ι₁_coPath, coSum_cocycles]
  · have hz : A.ι ≫ b ≫ (cocycles (ZMod 2) m).ι = coZero m := by
      rw [← Category.assoc, hb]
      rfl
    apply (cancel_mono (cocycles (ZMod 2) m).ι).mp
    rw [Category.assoc, hH, comp_coSum, hA, coPath_stationary _ _ hz, coSum_self]
    rfl

end HigherToposTheory.WielandTower
