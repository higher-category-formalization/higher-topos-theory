module

import Mathlib.Data.ZMod.Defs

/-!
# Nonreduced residue lifting

The residues modulo nine reduce modulo three. The residue root one of
`t^2 = 4` has a unique lift in its residue class, whereas the residue root
zero of `t^2 = 3` has none. These concrete computations distinguish the
étale lifting behavior over a nonreduced base. The witness is adapted from
@Yonoha's native source handoff in Hub #3746.
-/

namespace HigherToposTheory.Examples.NisnevichGenericStalk

/-- Reduction of residues modulo nine to residues modulo three, computed on
their canonical representatives. -/
def red (z : ZMod 9) : ZMod 3 := (z.val : ZMod 3)

theorem red_laws :
    red 0 = 0 ∧ red 1 = 1 ∧
    (∀ x y, red (x + y) = red x + red y) ∧
    (∀ x y, red (x * y) = red x * red y) := by decide

theorem nilpotent_fiber : ∀ x, red x = 0 ↔ x ^ 2 = 0 := by decide

theorem etale_root_and_ramified_failure :
    (1 : ZMod 3)^2 = red 4 ∧
    (7 : ZMod 9)^2 = 4 ∧ red 7 = 1 ∧
    (∀ z : ZMod 9, z^2 = 4 → red z = 1 → z = 7) ∧
    (1 : ZMod 9)^2 ≠ 4 ∧
    (0 : ZMod 3)^2 = red 3 ∧
    (∀ z : ZMod 9, z^2 ≠ 3) := by decide

end HigherToposTheory.Examples.NisnevichGenericStalk
