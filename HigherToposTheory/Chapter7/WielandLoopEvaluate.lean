module

public import HigherToposTheory.Chapter7.WielandLoopMap
public import HigherToposTheory.Chapter7.WielandLoopSides
public import HigherToposTheory.Chapter7.WielandTowerPointClasses
import all HigherToposTheory.Chapter7.WielandLoopMap

/-!
# Evaluating families of based loops

For the Wieland tower in HTT Warning 7.2.2.31, evaluation sends a family of
loops to a cylinder with constant ends. A pointed family also fixes the
basepoint along the whole parameter edge.
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}} (y : Y _⦋0⦌)

/-- Evaluation at the initial endpoint of any family of based loops. -/
theorem ι₀_loopEval (f : X ⟶ loopFiber y) :
    ι₀ ≫ f ▷ Δ[1] ≫ loopEval y = SSet.const y := by
  rw [ι₀_comp_assoc, loopEval_zero, comp_const]

/-- Evaluation at the final endpoint of any family of based loops. -/
theorem ι₁_loopEval (f : X ⟶ loopFiber y) :
    ι₁ ≫ f ▷ Δ[1] ≫ loopEval y = SSet.const y := by
  rw [ι₁_comp_assoc, loopEval_one, comp_const]

/-- The family of constant loops evaluates to the constant cylinder. -/
theorem const_loopEval :
    (SSet.const (loopPoint y) : X ⟶ loopFiber y) ▷ Δ[1] ≫ loopEval y = SSet.const y :=
  loopEval_const y

/-- A pointed family evaluates to a cylinder fixed on all three loop sides. -/
theorem isLoopAt_loopEval (x : X _⦋0⦌) (y : Y _⦋0⦌) (f : PMap x (loopPoint y)) :
    IsLoopAt x y (f.map ▷ Δ[1] ≫ loopEval y) := by
  refine ⟨ι₀_loopEval y f.map, ι₁_loopEval y f.map, ?_⟩
  have hf : f.map.app _ x = loopPoint y := by
    simpa using f.map_eq_of_mem x (Subcomplex.mem_ofSimplex_obj x)
  rw [lift_whiskerRight_assoc, const_comp, hf]
  simpa only [lift_whiskerRight_assoc, comp_const] using
    congrArg (lift (𝟙 (Δ[1] : SSet.{0})) (𝟙 _) ≫ ·) (const_loopEval (X := Δ[1]) y)

end HigherToposTheory.WielandTower
