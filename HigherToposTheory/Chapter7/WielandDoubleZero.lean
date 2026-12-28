module

public import HigherToposTheory.Chapter7.WielandDoubleCoefficient

/-!
# Zero and degree transport for double loops

The generator and square tests for the first mapping fiber in HTT Warning
7.2.2.31 compare representatives on both intervals, including in degrees
where the coefficient is forced to vanish.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The zero coefficient gives the constant double loop in every degree. -/
theorem doubleLoopCoordinate_zero (m : ℕ) :
    doubleLoopCoordinate m ⟨0, fun _ => rfl⟩ = emZero m := by
  cases m with
  | zero => rfl
  | succ n => rw [doubleLoopCoordinate, cyclicLoopCoordinate_zero, loopCoboundary_emZero]

/-- Transporting the target degree preserves the representative of a coefficient. -/
theorem doubleLoopCoordinate_eqToHom {m n : ℕ} (h : m = n)
    (a : {a : ZMod 2 // m - 1 - 1 = 0 → a = 0})
    (b : {b : ZMod 2 // n - 1 - 1 = 0 → b = 0}) (hab : a.val = b.val) :
    doubleLoopCoordinate m a ≫ eqToHom (congrArg EM h) = doubleLoopCoordinate n b := by
  subst n
  rw [eqToHom_refl, Category.comp_id, Subtype.ext hab]

end HigherToposTheory.WielandTower
