module

import HigherToposTheory.Chapter7.WielandFourFlat
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Instability bounds for four-face evaluations
-/

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

-- Each example violates just one bound, in the order tested by diagonal.
example (c : Co 2 ⦋4⦌) : diagonal 0 3 c = 0 := by
  simp [diagonal]

example (c : Co 3 ⦋5⦌) : diagonal 0 0 c = 0 := by
  simp [diagonal]

example (c : Co 2 ⦋5⦌) : diagonal 1 2 c = 0 := by
  simp [diagonal]

-- Sq³ is unstable in degree two, whichever factor contains it.
example (c : Co 2 ⦋7⦌) :
    nested (N := 7) 0 3 0 rfl c = 0 ∧ nested (N := 7) 3 0 0 rfl c = 0 ∧
    pair (⟨0, 3, 0, rfl⟩ : MixPair 2 6) c = 0 := by
  simp [pair, nested]

-- At s = n = 2 the inner squares are Sq⁰ and the outer square is Sq².
-- This cochain detects strictly increasing triangles.
private def triangle : Co 2 ⦋4⦌ := fun α =>
  if α.toOrderHom 0 < α.toOrderHom 1 ∧ α.toOrderHom 1 < α.toOrderHom 2 then 1 else 0

example : diagonal 0 2 triangle (𝟙 ⦋4⦌) = 1 ∧
    diagonal 0 2 triangle (SimplexCategory.const _ _ 0) = 0 := by
  have eval (β : ⦋4⦌ ⟶ ⦋4⦌) : diagonal 0 2 triangle β =
      triangle (frontFace 2 2 ≫ β) * triangle (backFace 2 2 ≫ β) := by
    rw [diagonal, dite_eq_left (by decide), readFlat _ rfl rfl, cupKFun_self_eq_self]
    exact cupKFun_zero_eq_awCup triangle triangle β
  rw [eval, eval]
  constructor <;> rfl

end HigherToposTheory.WielandTower.FourFace
