module

public import HigherToposTheory.Chapter7.WielandLoopCochain
public import HigherToposTheory.Chapter7.WielandLoopClassProjection
public import HigherToposTheory.Chapter7.WielandLoopCoefficientFaithful

/-!
# Uniqueness of cyclic loop coefficients

In the connecting test for HTT Warning 7.2.2.31, a pointed loop class
determines its entire shifted tuple, even for an infinite product.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Projecting the identity push of a loop class recovers each coefficient. -/
theorem cyclicLoopClass_injective {ι : Type} (d : ι → ℕ) :
    Function.Injective (cyclicLoopClass d) := by
  intro a b h
  funext i
  have hi := cyclicLoopClass_coordinate d (gemPoint d) (𝟙 _) rfl (cyclicLoopMap d a) b
    (by
      refine Eq.trans ?_ h
      apply pushClass_loopMap_of_loopSides _ _ _ _ _ (cyclicLoopMap d a)
      rw [Category.comp_id]
      exact RelCylinder.refl _ _) i
  rw [Category.id_comp, ← Category.assoc, cyclicLoopMap_eval, gemLift_projection] at hi
  exact cyclicLoopCoordinate_injective (d i) (a i) (b i) hi

/-- A pointed loop class determines its cochain on the next resolution term. -/
theorem loopCochain_injective (M : UnstableModule) (s t : ℕ) :
    Function.Injective (loopCochain M s t) :=
  (cyclicLoopClass_injective _).comp (loopCoefficientEquiv M s t).injective

end HigherToposTheory.WielandTower
