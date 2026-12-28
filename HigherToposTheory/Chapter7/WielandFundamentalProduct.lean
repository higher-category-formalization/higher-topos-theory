module

public import HigherToposTheory.Chapter7.WielandFundamentalSquare
public import HigherToposTheory.Chapter7.WielandUnaryDecomposable
import HigherToposTheory.Chapter7.WielandCupAnnihilation
import HigherToposTheory.Chapter7.WielandCupDiagonal
import HigherToposTheory.Chapter7.WielandDecomposableZero

/-!
# The fundamental square as a positive-degree product

For HTT Warning 7.2.2.31, the pointed identity supplies both factors of
the fundamental square in the first possible product degree.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- In positive degree the fundamental square is decomposable. -/
theorem fundamentalSquare_decomposable {n : ℕ} (hn : 0 < n) :
    UnaryDecomposable n (n + n) (fundamentalSquare n) := by
  have hc := cup_point (zeroVertex (ZMod 2) n) (𝟙 (EM n)) (𝟙 (EM n)) rfl rfl
  rw [fundamentalSquare, ← cup_diagonal (zeroVertex (ZMod 2) n) (𝟙 (EM n)) rfl hc]
  exact .cup hn hn (𝟙 (EM n)) (𝟙 (EM n)) rfl rfl hc

/-- Unary suspension kills the fundamental square on every successor coordinate. -/
theorem fundamentalSquare_suspension_zero (n : ℕ) :
    unarySuspension n (n + 1 + n) (fundamentalSquare (n + 1)) = 0 :=
  (fundamentalSquare_decomposable (Nat.succ_pos n)).suspension_zero

end HigherToposTheory.WielandTower
