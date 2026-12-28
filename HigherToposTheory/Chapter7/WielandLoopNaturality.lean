module

public import HigherToposTheory.Chapter7.WielandLoopBridge
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Naturality of based loop evaluation

For the tower in HTT Warning 7.2.2.31, compare the image of a pointed loop
class with a proposed representative by working on the evaluated cylinders.
-/

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y Z : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- Evaluating a family after applying the loop map postcomposes its cylinder by `f`. -/
theorem loopMap_loopEval (u : Z ⟶ loopFiber x) :
    (u ≫ loopMap f x y hf) ▷ Δ[1] ≫ loopEval y = u ▷ Δ[1] ≫ loopEval x ≫ f := by
  rw [comp_whiskerRight, Category.assoc, loopEval, ← uncPath_comp, loopMap,
    fiberLift_path, uncPath_curry]

/-- A homotopy fixing both ends and the basepoint path identifies the pushed class. -/
theorem pushClass_loopMap_of_loopSides {z : Z _⦋0⦌}
    (u : PMap z (loopPoint x)) (v : PMap z (loopPoint y))
    (h : RelCylinder (loopSides z) (u.map ▷ Δ[1] ≫ loopEval x ≫ f)
      (v.map ▷ Δ[1] ≫ loopEval y)) :
    pushClass (loopMap f x y hf) (loopMap_point f x y hf) u.homotopyClass =
      v.homotopyClass := by
  rw [pushClass_mk]
  apply homotopyClass_eq_of_loopSides
  change RelCylinder _ ((u.map ≫ loopMap f x y hf) ▷ Δ[1] ≫ loopEval y) _
  rw [loopMap_loopEval]
  exact h

end HigherToposTheory.WielandTower
