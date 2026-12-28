module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Shifting the square action in the Wieland tower

For the realization argument for HTT Warning 7.2.2.31, a class in degree
`k - t` contributes in degree `k` only when `t ≤ k`. In particular a square
starting below the shift vanishes even when it lands above the shift.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- The Pi instances require an index in Type. Transfer them along PLift so
that a shifted class can still be applied directly to a proof of the bound. -/
def shiftedAction.liftIndex (P : Prop) (A : Type) : (P → A) ≃ (PLift P → A) :=
  Equiv.plift.symm.arrowCongr (Equiv.refl A)

local instance shiftedAction.gradeGroup (P : Prop) (A : Type) [AddCommGroup A] :
     AddCommGroup (P → A) :=
  (shiftedAction.liftIndex P A).addCommGroup

local instance shiftedAction.gradeModule (P : Prop) (A : Type) [AddCommGroup A] [Module (ZMod 2) A] :
    Module (ZMod 2) (P → A) :=
  (shiftedAction.liftIndex P A).addEquiv.module (ZMod 2)

/-- Linear transport between equal degrees of the original action. -/
def shiftedAction.regrade (M : SquareAction) {a b : ℕ} (h : a = b) :
    M.grade a →ₗ[ZMod 2] M.grade b :=
  h ▸ LinearMap.id

private theorem regrade_apply (M : SquareAction) {a b : ℕ} (h : a = b) (x : M.grade a) :
    shiftedAction.regrade M h x = Eq.rec (motive := fun n _ => M.grade n) x h := by
  subst b
  rfl

/-- Shift a square action up by `t`, extending it by zero in lower degrees. -/
def shiftedAction (M : SquareAction) (t : ℕ) : SquareAction where
  grade k := (t ≤ k) → M.grade (k - t)
  sq i k := if hk : t ≤ k then
    { toFun := fun x _ => shiftedAction.regrade M (show k - t + i = k + i - t by omega)
        (M.sq i (k - t) (x hk))
      map_add' := by
        intro x y
        funext h
        change shiftedAction.regrade M (show k - t + i = k + i - t by omega)
          (M.sq i (k - t) (x hk + y hk)) = _
        rw [map_add, map_add]
        rfl
      map_smul' := by
        intro c x
        funext h
        change shiftedAction.regrade M (show k - t + i = k + i - t by omega)
          (M.sq i (k - t) (c • x hk)) = _
        rw [map_smul, map_smul]
        rfl }
    else 0
  sq_zero k x := by
    funext hk
    rw [dite_eq_left (show t ≤ k from hk)]
    exact M.sq_zero (k - t) (x hk)
  unstable := by
    intro i k hi x
    split
    · rename_i hk
      funext h
      change shiftedAction.regrade M (show k - t + i = k + i - t by omega)
        (M.sq i (k - t) (x hk)) = 0
      rw [M.unstable (by omega), map_zero]
    · rfl

/-- Evaluate a shifted class at a proof that its degree reaches the shift. -/
def shiftedEval (M : SquareAction) (t k : ℕ) (hk : t ≤ k) :
    (shiftedAction M t).grade k →ₗ[ZMod 2] M.grade (k - t) where
  toFun x := x hk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Squares vanish on the grades below the shift. -/
theorem shiftedAction_sq_low (M : SquareAction) (t i k : ℕ)
    (x : (shiftedAction M t).grade k) (hk : k < t) :
    (shiftedAction M t).sq i k x = 0 := by
  simp only [shiftedAction, dite_eq_right (Nat.not_le_of_lt hk)]
  rfl

/-- Above the cutoff the square is the original square in the shifted degree. -/
theorem shiftedAction_sq (M : SquareAction) (t i k : ℕ)
    (x : (shiftedAction M t).grade k) (hk : t ≤ k) (hki : t ≤ k + i) :
    ((shiftedAction M t).sq i k x) hki =
      Eq.rec (motive := fun n _ => M.grade n) (M.sq i (k - t) (x hk))
        (show k - t + i = k + i - t by omega) := by
  simp only [shiftedAction, dite_eq_left hk]
  exact regrade_apply M _ _

end HigherToposTheory.WielandTower
