module

public import HigherToposTheory.Chapter7.WielandUnitDescent

/-!
# Zero representatives at consecutive shifts

The zero representatives satisfy the loop unit comparison even when
truncated subtraction leaves the upper degree at zero.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

private theorem relativeDescent_zero {X : SSet.{0}} (A : X.Subcomplex)
    (m n : ℕ) (h : n = m - 1) :
    RelativeDescent A m (emZero m) (emZero n ≫ eqToHom (congrArg EM h)) := by
  subst n
  rw [eqToHom_refl, Category.comp_id]
  cases m with
  | zero => rfl
  | succ m =>
    change RelCylinder (relativeSides A) (emZero (m + 1)) (loopCoboundary (emZero m))
    rw [loopCoboundary_emZero]
    exact .refl _ _

/-- The zero map descends to zero along the shifted loop unit in every degree. -/
theorem unitDescent_zero {ι : Type} (d : ι → ℕ) (t k : ℕ) :
    UnitDescent d t k (emZero _) (emZero _) := by
  rw [UnitDescent, comp_emZero, comp_emZero]
  exact relativeDescent_zero _ _ _ (Nat.sub_sub k t 1).symm

end HigherToposTheory.WielandTower
