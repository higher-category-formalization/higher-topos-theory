module

public import HigherToposTheory.Chapter7.WielandCyclicLoopCoordinate
public import HigherToposTheory.Chapter7.WielandLoopPullback

/-!
# The loop unit in one Eilenberg–MacLane coordinate

For the tower comparison in HTT Warning 7.2.2.31, pulling the universal
loop back along a realized cyclic coefficient gives its chosen loop exactly.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The identity cocycle gives the universal loop in successor degrees.
The discrete target in degree zero receives the constant loop. -/
def loopUnitCoordinate : (m : ℕ) → (EM (m - 1) ⊗ Δ[1] ⟶ EM m)
  | 0 => emZero 0
  | m + 1 => loopCoboundary (𝟙 (EM m))

theorem loopUnitCoordinate_loop (m : ℕ) :
    IsLoopAt (zeroVertex (ZMod 2) (m - 1)) (zeroVertex (ZMod 2) m)
      (loopUnitCoordinate m) := by
  cases m with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n => exact isLoopAt_loopCoboundary _ (𝟙 (EM n)) rfl

theorem loopUnitCoordinate_realize (m : ℕ) (a : {a : ZMod 2 // m - 1 = 0 → a = 0}) :
    realizeCoefficient (m - 1) a ▷ Δ[1] ≫ loopUnitCoordinate m = cyclicLoopCoordinate m a := by
  cases m with
  | zero => rfl
  | succ n =>
    exact (comp_loopCoboundary (realizeCoefficient n a) (𝟙 (EM n))).trans
      (congrArg loopCoboundary (Category.comp_id (realizeCoefficient n a)))

end HigherToposTheory.WielandTower
