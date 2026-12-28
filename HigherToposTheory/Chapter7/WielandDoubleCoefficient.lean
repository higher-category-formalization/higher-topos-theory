module

public import HigherToposTheory.Chapter7.WielandCyclicLoopCoordinate
public import HigherToposTheory.Chapter7.WielandRelativeDesuspension
public import HigherToposTheory.Chapter7.WielandRelativeLoopZero

/-!
# Double loops on the cyclic nerve

For the first mapping fiber in HTT Warning 7.2.2.31, the outer loop must
stay zero over both ends and the basepoint path of the inner loop.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane

/-- Loop the cyclic representative once more, using the constant map in degree zero. -/
def doubleLoopCoordinate : (m : ℕ) → {z : ZMod 2 // m - 1 - 1 = 0 → z = 0} →
    ((B2 ⊗ Δ[1]) ⊗ Δ[1] ⟶ EM m)
  | 0, _ => emZero 0
  | n + 1, a => loopCoboundary (cyclicLoopCoordinate n a)

theorem doubleLoopCoordinate_sides (m : ℕ) (a : {z : ZMod 2 // m - 1 - 1 = 0 → z = 0}) :
    (relativeSides (loopSides b2)).ι ≫ doubleLoopCoordinate m a = emZero m := by
  cases m with
  | zero => rfl
  | succ n =>
    apply relativeSides_loopCoboundary_zero
    rw [← comp_emZero (loopSides b2).ι, loopSides_eq_iff]
    exact cyclicLoopCoordinate_loop n a

/-- Removing the outer loop recovers the prescribed cyclic loop even at truncation. -/
theorem doubleLoopCoordinate_descent (m : ℕ) (a : {z : ZMod 2 // m - 1 - 1 = 0 → z = 0}) :
    RelativeDescent (loopSides b2) m (doubleLoopCoordinate m a)
      (cyclicLoopCoordinate (m - 1) a) := by
  cases m with
  | zero => rfl
  | succ n => exact RelCylinder.refl _ _

end HigherToposTheory.WielandTower
