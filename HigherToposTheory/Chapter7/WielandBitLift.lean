module

public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import Mathlib.Data.ZMod.Basic

/-!
# Integral lifts of mod-two cochains

The lift by representatives in `{0, 1}` and the halved coboundary make sense
before imposing the cocycle condition.
-/

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {n : ℕ} {m : SimplexCategory}

/-- Lift each value to its least nonnegative integer representative. -/
def bitLift (c : (⦋n⦌ ⟶ m) → ZMod 2) : (⦋n⦌ ⟶ m) → ℤ :=
  fun x ↦ (c x).val

/-- Divide the integral coboundary of the bit lift by two using integer division. -/
def halfLift (c : (⦋n⦌ ⟶ m) → ZMod 2) : (⦋n + 1⦌ ⟶ m) → ℤ :=
  fun β ↦ cobdry (bitLift c) β / 2

lemma halfLift_normalized {c : (⦋n⦌ ⟶ m) → ZMod 2} (hn : IsNormalized (ZMod 2) c) :
    IsNormalized ℤ (halfLift c) := by
  have h : IsNormalized ℤ (bitLift c) := by
    intro α hα
    simp [bitLift, hn α hα]
  intro β hβ
  simp [halfLift, isNormalized_cobdry h β hβ]

@[simp]
lemma halfLift_zero : halfLift (0 : (⦋n⦌ ⟶ m) → ZMod 2) = 0 := by
  funext β
  simp [halfLift, cobdry, bitLift]

lemma halfLift_comp {m' : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2) (θ : m' ⟶ m)
    (β : ⦋n + 1⦌ ⟶ m') :
    halfLift (fun α ↦ c (α ≫ θ)) β = halfLift c (β ≫ θ) :=
  congrArg (fun z : ℤ ↦ z / 2) (cobdry_comp (bitLift c) θ β)

end HigherToposTheory.WielandTower
