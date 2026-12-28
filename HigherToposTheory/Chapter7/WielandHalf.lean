module

public import Mathlib.Data.ZMod.Basic

/-!
# The carry in a mod-two integral lift

For the comparison of the first Steenrod square with the connecting operation
in the Wieland tower (HTT Warning 7.2.2.31), halving a sum contributes one
extra bit precisely when both summands are odd.
-/

public section

namespace HigherToposTheory.WielandTower

/-- The residue modulo two of the Euclidean quotient by two. -/
def halfBit (z : ℤ) : ZMod 2 := ((z / 2 : ℤ) : ZMod 2)

@[simp]
theorem halfBit_zero : halfBit 0 = 0 := by
  simp [halfBit]

theorem halfBit_add (a b : ℤ) :
    halfBit (a + b) = halfBit a + halfBit b + (a : ZMod 2) * b := by
  unfold halfBit
  rw [Int.add_ediv_of_pos (by decide : (0 : ℤ) < 2), Int.cast_add, Int.cast_add]
  congr 1
  rw [← ZMod.intCast_mod a 2, ← ZMod.intCast_mod b 2]
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]

theorem halfBit_sub (a b : ℤ) (h : ((a - b : ℤ) : ZMod 2) = 0) :
    halfBit (a - b) = halfBit a + halfBit b := by
  have e := halfBit_add (a - b) b
  rw [sub_add_cancel, h, zero_mul, add_zero] at e
  simpa only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using
    (eq_sub_iff_add_eq.mpr e.symm)

@[simp]
theorem halfBit_val (x : ZMod 2) : halfBit x.val = 0 := by
  have hx := x.val_lt
  rw [halfBit, show (x.val : ℤ) / 2 = 0 by omega, Int.cast_zero]

end HigherToposTheory.WielandTower
