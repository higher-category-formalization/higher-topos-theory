module

public import HigherToposTheory.Chapter7.WielandFreeCycleData
public import Mathlib.Algebra.Module.Pi

/-!
# Normalized cochains from linear functionals on simplex coordinates
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FreeCycle

variable {X : SSet.{0}} {n : ℕ}

/-- Applying a linear functional to the simplex coordinates gives a normalized
cochain because every degenerate simplex has zero coordinate function. -/
theorem normalized (L : (NC X n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ d : NC X n, ∀ u, d.val u = L (coord u) := by
  refine ⟨⟨fun u => L (coord u), ?_⟩, fun _ => rfl⟩
  intro k y α hα
  have h : coord (X.map α.op y) = 0 := funext fun d => d.property k y α hα
  exact (congrArg L h).trans (map_zero L)

end HigherToposTheory.WielandTower.FreeCycle
