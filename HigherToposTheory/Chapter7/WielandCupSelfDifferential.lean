module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod SimplicialEilenbergMacLane

/-- For a mod-two self cup the two lower cup terms in the coboundary formula cancel. -/
theorem cobdry_cup_self {k n N : ℕ} (h : n + n = N + k) {m : SimplexCategory}
    (a : (⦋n⦌ ⟶ m) → ZMod 2) :
    cobdry (cupKFun (k := k) (N := N) h a a) =
      cupKFun (k := k) (N := N + 1) (by omega) (cobdry a) a +
      cupKFun (k := k) (N := N + 1) (by omega) a (cobdry a) := by
  cases k with
  | zero =>
    simp only [Nat.add_zero] at h
    subst N
    exact cobdry_cupKFun_zero a a
  | succ k =>
    rw [cobdry_cupKFun_succ h a a, add_assoc]
    funext β
    simp only [Pi.add_apply, zmod2_add_self, add_zero]

end HigherToposTheory.WielandTower
