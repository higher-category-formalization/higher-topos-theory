module

public import Mathlib.Algebra.Module.Submodule.Range
public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.WielandShiftAdem

/-!
# Pullback on shifted pointed cohomology

For the correction problem in HTT Warning 7.2.2.31, a shifted class comes
from the base exactly when each visible value does. Below the shift this
condition is vacuous, even for a square whose target reaches the shift.
-/

@[expose] public noncomputable section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

private theorem map_sq_transport {M N : SquareAction} (p : M.Hom N)
    (i n d : ℕ) (e : n + i = d) (a : M.grade n) :
    p.map d (Eq.rec (motive := fun k _ => M.grade k) (M.sq i n a) e) =
      Eq.rec (motive := fun k _ => N.grade k) (N.sq i n (p.map n a)) e := by
  subst d
  exact p.comm_sq i n a

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} (f : PMap x y) (t : ℕ)
    (hx : (pointedSquares x).Adem) (hy : (pointedSquares y).Adem)

/-- Pointed pullback as a morphism of shifted unstable modules. -/
def shiftedPullback :
    (shiftedModule (pointedSquares y) t hy).Hom (shiftedModule (pointedSquares x) t hx) :=
  show (shiftedAction (pointedSquares y) t).Hom (shiftedAction (pointedSquares x) t) from
  { map k :=
      { toFun := fun a h => (pointedPullHom f).map (k - t) (a h)
        map_add' := fun a b => funext fun h => map_add ((pointedPullHom f).map (k - t)) (a h) (b h)
        map_smul' := fun c a => funext fun h => map_smul ((pointedPullHom f).map (k - t)) c (a h) }
    comm_sq i k a := by
      rcases lt_or_ge k t with hk | hk
      · rw [shiftedAction_sq_low _ _ _ _ _ hk, map_zero, shiftedAction_sq_low _ _ _ _ _ hk]
      · funext h
        rw [shiftedAction_sq (pointedSquares x) t i k _ hk h]
        change (pointedPullHom f).map (k + i - t)
          (((shiftedAction (pointedSquares y) t).sq i k a) h) = _
        rw [shiftedAction_sq (pointedSquares y) t i k a hk h]
        exact map_sq_transport (pointedPullHom f) i (k - t) (k + i - t) (by omega) (a hk) }

/-- In a visible degree, shifted pullback evaluates to ordinary pointed pullback. -/
theorem shiftedPullback_apply (k : ℕ) (a : (shiftedModule (pointedSquares y) t hy).grade k)
    (h : t ≤ k) :
    (shiftedPullback f t hx hy).map k a h = pointPullLinear f (k - t) (a h) := rfl

/-- Membership in the shifted image is detected on the visible pointed classes. -/
theorem shiftedPullback_range_iff (k : ℕ) (a : (shiftedModule (pointedSquares x) t hx).grade k) :
    a ∈ LinearMap.range ((shiftedPullback f t hx hy).map k) ↔
      ∀ h : t ≤ k, a h ∈ LinearMap.range (pointPullLinear f (k - t)) := by
  constructor
  · rintro ⟨b, rfl⟩ h
    exact ⟨b h, rfl⟩
  · intro ha
    choose b hb using fun h => (LinearMap.mem_range (f := pointPullLinear f (k - t))).mp (ha h)
    exact ⟨b, funext hb⟩

end HigherToposTheory.WielandTower
