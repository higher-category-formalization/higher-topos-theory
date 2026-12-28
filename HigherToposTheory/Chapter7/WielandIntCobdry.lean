module

public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import Mathlib.Data.ZMod.Basic

/-!
# Integral coboundaries and reduction modulo two

When an integral cochain reduces to a cocycle, half its coboundary is an
integral cocycle representing the connecting class.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

theorem cobdry_intCast {n : ℕ} {m : SimplexCategory} (v : (⦋n⦌ ⟶ m) → ℤ)
    (β : ⦋n + 1⦌ ⟶ m) :
    cobdry (fun x => (v x : ZMod 2)) β = (↑(cobdry v β) : ZMod 2) := by
  simp only [cobdry, Int.cast_sum, zsmul_eq_mul, Int.cast_mul, Int.cast_id]

theorem cobdry_half_closed {n : ℕ} {m : SimplexCategory} (v : (⦋n⦌ ⟶ m) → ℤ)
    (h : ∀ β, (↑(cobdry v β) : ZMod 2) = 0) :
    cobdry (fun β => cobdry v β / 2) = 0 := by
  let w := fun β => cobdry v β / 2
  have hw : w + w = cobdry v := by
    funext β
    have hd : (2 : ℤ) ∣ cobdry v β := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (h β)
    rw [Pi.add_apply, ← two_mul]
    exact Int.mul_ediv_cancel' hd
  have hz := cobdry_cobdry v
  rw [← hw, cobdry_add] at hz
  funext γ
  change cobdry w γ = 0
  have hγ : cobdry w γ + cobdry w γ = 0 := congrFun hz γ
  omega

end HigherToposTheory.WielandTower
