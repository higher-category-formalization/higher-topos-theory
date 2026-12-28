module

public import HigherToposTheory.Chapter7.WielandLoopCoboundary
public import HigherToposTheory.Chapter7.WielandRelCylinder
import HigherToposTheory.Chapter7.WielandCylinderLift

/-!
# Transporting cochain lifts relative to the loop sides

For HTT Warning 7.2.2.31, comparing two loop coboundaries requires a lift
of the second loop with the prescribed endpoints of the first cochain path.
Transport along a relative cylinder also preserves the path over the basepoint.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {m : ℕ}

/-- Transport a primitive along a homotopy of its coboundary, fixing its restriction to `A`. -/
theorem exists_boundary_lift_rel (A : X.Subcomplex) (u : X ⟶ cochains (ZMod 2) m)
    (g : X ⟶ EM (m + 1)) (h : RelCylinder A (u ≫ coboundaryToCocycles (ZMod 2) m) g) :
    ∃ v : X ⟶ cochains (ZMod 2) m, v ≫ coboundaryToCocycles (ZMod 2) m = g ∧
      A.ι ≫ v = A.ι ≫ u := by
  obtain ⟨H, h₀, h₁, hA⟩ := h
  obtain ⟨L, hL, _, hLA⟩ :=
    exists_relCylinder_lift A (coboundaryToCocycles (ZMod 2) m) u H h₀ hA
  refine ⟨ι₁ ≫ L, by rw [Category.assoc, hL, h₁], ?_⟩
  rw [← ι₁_comp_assoc, hLA, ι₁_fst_assoc]

/-- Lift the loop of `b` by a path from zero to `a` that stays zero over `x`. -/
theorem exists_coPath_lift_rel (x : X _⦋0⦌) (a b : X ⟶ EM m)
    (ha : a.app _ x = zeroVertex (ZMod 2) m)
    (h : RelCylinder (loopSides x) (loopCoboundary a) (loopCoboundary b)) :
    ∃ v : X ⊗ Δ[1] ⟶ cochains (ZMod 2) m,
      v ≫ coboundaryToCocycles (ZMod 2) m = loopCoboundary b ∧
      ι₀ ≫ v = coZero m ∧ ι₁ ≫ v = a ≫ (cocycles (ZMod 2) m).ι ∧
      lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ v = coZero m := by
  obtain ⟨v, hv, hs⟩ := exists_boundary_lift_rel (loopSides x)
    (coPath (a ≫ (cocycles (ZMod 2) m).ι)) (loopCoboundary b) h
  obtain ⟨h₀, h₁, hx⟩ := (loopSides_eq_iff x _ _).mp hs
  refine ⟨v, hv, h₀.trans (ι₀_coPath _), h₁.trans (ι₁_coPath _), hx.trans ?_⟩
  have hz : (SSet.const x : Δ[1] ⟶ X) ≫ a ≫ (cocycles (ZMod 2) m).ι = coZero m := by
    rw [← Category.assoc, SSet.const_comp, ha]
    rfl
  -- The diagonal traces the basepoint path inside the stationary square.
  exact congrArg (lift (𝟙 _) (𝟙 _) ≫ ·) (coPath_stationary _ _ hz)

end HigherToposTheory.WielandTower
