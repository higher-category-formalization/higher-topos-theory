module

public import HigherToposTheory.Chapter7.WielandLoopNaturality
import HigherToposTheory.Chapter7.WielandCylinderRestriction

/-!
# Pointed homotopies and the action on loop classes

In the tower comparison for HTT Warning 7.2.2.31, a pointed homotopy of
attaching maps suffices to compare their actions on based loop classes.
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

/-- Pointed homotopic maps induce the same action on families of based loops. -/
theorem pushLoop_of_relCylinder {X Y Z : SSet.{0}}
    {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌} {f g : X ⟶ Y}
    (hf : f.app _ x = y) (hg : g.app _ x = y)
    (h : RelCylinder (.ofSimplex x) f g) (a : PClass z (loopPoint x)) :
    pushClass (loopMap f x y hf) (loopMap_point f x y hf) a =
      pushClass (loopMap g x y hg) (loopMap_point g x y hg) a := by
  obtain ⟨u, rfl⟩ := a.eq_homotopyClass
  rw [pushClass_mk (loopMap g x y hg)]
  apply pushClass_loopMap_of_loopSides f x y hf u
  rw [RelativeMorphism.ofSimplex₀_map, loopMap_loopEval]
  simpa only [Category.assoc] using
    h.precomp_pointed (loopSides z) (u.map ▷ Δ[1] ≫ loopEval x)
      ((isLoopAt_iff z x _).mp (isLoopAt_loopEval z x u))

end HigherToposTheory.WielandTower
