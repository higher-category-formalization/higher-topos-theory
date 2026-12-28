module

public import HigherToposTheory.Chapter7.WielandRelativeAttachment
public import HigherToposTheory.Chapter7.WielandRelativeSidesPoint

/-!
# Reading a relative attaching coordinate on the cyclic nerve

Specializing the fixed subcomplex to the basepoint recovers the coefficient
of the same attaching map used for arbitrary relative families.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane

/-- The attaching coordinate reads the prescribed cyclic loop coefficient,
including the truncated degree where the representative must be zero. -/
theorem RelativeAction.eval {X Y : SSet.{0}} {f : X ⟶ Y} {x : X _⦋0⦌} {y : Y _⦋0⦌}
    {hf : f.app _ x = y} {m : ℕ} {g : Y ⟶ EM m}
    {c : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ EM (m - 1)}
    (h : RelativeAction f x y hf m g c) (u : B2 ⟶ loopFiber y)
    (hu : u.app _ b2 = loopPoint y) (b : {z : ZMod 2 // m - 1 = 0 → z = 0})
    (hb : RelCylinder (loopSides b2) (u ▷ Δ[1] ≫ loopEval y ≫ g) (cyclicLoopCoordinate m b)) :
    evalAlt ((u ≫ loopInclusion f x y hf) ≫ c) = b.val := by
  have hu' : (Subcomplex.ofSimplex b2).ι ≫ u = SSet.const (loopPoint y) := by
    rw [Subcomplex.ofSimplex_ι, const_comp, hu]
  have hr : (Subcomplex.ofSimplex b2).ι ≫ realizeCoefficient (m - 1) b = emZero (m - 1) := by
    rw [Subcomplex.ofSimplex_ι, const_comp, realizeCoefficient_point]
    rfl
  have hd : RelativeDescent (.ofSimplex b2) m (u ▷ Δ[1] ≫ loopEval y ≫ g)
      (realizeCoefficient (m - 1) b) := by
    cases m with
    | zero =>
      change realizeCoefficient 0 b = emZero 0
      rw [realizeCoefficient, b.property rfl, smulCocycle_zero]
      rfl
    | succ n =>
      rw [RelativeDescent, relativeSides_ofSimplex]
      exact hb
  obtain ⟨H, h₀, h₁, _⟩ := h _ u hu' _ hr hd
  refine Eq.trans (evalAlt_eq_of_homotopy ?_) (evalAlt_realizeCoefficient (m - 1) b)
  exact ⟨H, h₀, h₁, by ext ⟨n⟩ ⟨⟨_, hx⟩, _⟩; exact hx.elim⟩

end HigherToposTheory.WielandTower
