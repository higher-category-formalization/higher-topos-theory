module

public import HigherToposTheory.Chapter7.WielandCochainInterpolate
public import HigherToposTheory.Chapter7.WielandLoopCoboundary
public import HigherToposTheory.Chapter7.WielandLoopLift

/-!
# Reducing pointed loops to cocycles one degree lower

For the Wieland tower, compare a cochain lift of the loop with the canonical
path to its endpoint. The two paths agree on both ends and over the basepoint,
so interpolation preserves all three restrictions.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Every pointed loop in the next degree is homotopic relative to the fixed
sides to the coboundary of a path to a pointed cocycle. -/
theorem exists_loopCoboundary {X : SSet.{0}} {m : ℕ} (x : X _⦋0⦌)
    (H : X ⊗ Δ[1] ⟶ EM (m + 1)) (h : IsLoopAt x (zeroVertex (ZMod 2) _) H) :
    ∃ c : X ⟶ EM m, c.app _ x = zeroVertex (ZMod 2) m ∧
      RelCylinder (loopSides x) H (loopCoboundary c) := by
  obtain ⟨L, c, rfl, h₀, hx, h₁, hc⟩ := exists_loop_lift x H h
  refine ⟨c, hc, RelCylinder.postcomp ?_ (coboundaryToCocycles (ZMod 2) m)⟩
  apply relCylinder_cochains
  refine (loopSides_eq_iff x _ _).2 ⟨h₀, h₁, hx.trans ?_⟩
  have hz : (SSet.const x : Δ[1] ⟶ X) ≫ c ≫ (cocycles (ZMod 2) m).ι = coZero m := by
    rw [← Category.assoc, SSet.const_comp, hc]
    rfl
  -- Restrict stationarity along the diagonal of the parameter square.
  exact congrArg (lift (𝟙 _) (𝟙 _) ≫ ·) (coPath_stationary _ _ hz).symm

end HigherToposTheory.WielandTower
