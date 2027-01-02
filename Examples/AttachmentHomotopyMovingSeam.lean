module

import HigherToposTheory.Chapter1.AttachmentHomotopyInvariance

/-! Moving attachment and noncommuting-map regressions for the actual
relative round-trip homotopy and homotopy-equivalence composition. -/

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval

namespace HigherToposTheory.AttachmentHomotopy.B46Regression

noncomputable section

private def swap : C(I × I, I × I) := (Homeomorph.prodComm I I).toHomotopyEquiv.toFun
private def flipFirst : C(I × I, I × I) :=
  (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl I)).toHomotopyEquiv.toFun

-- These two actual maps do not commute, so the order in he_comp matters.
private theorem noncommuting_composite :
    HE (flipFirst.comp swap) ∧
      (flipFirst.comp swap) (0, 0) ≠ (swap.comp flipFirst) (0, 0) := by
  constructor
  · exact he_comp ((he_iff_nonempty_homotopyEquiv swap).2
        ⟨(Homeomorph.prodComm I I).toHomotopyEquiv, rfl⟩)
      ((he_iff_nonempty_homotopyEquiv flipFirst).2
        ⟨(unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl I)).toHomotopyEquiv, rfl⟩)
  · intro h
    have hh := congrArg Prod.fst h
    change unitInterval.symm (0 : I) = (0 : I) at hh
    rw [unitInterval.symm_zero] at hh
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Subtype.val hh)

-- The identity attaching inclusion has an explicit cylinder retract. The
-- attachment itself moves from the old endpoint 0 to the old endpoint 1.
private def inc : C(I, I) := ContinuousMap.id I
private def moving : C(I × I, I) := ContinuousMap.fst
private def retract : C(I × I, U inc) := right (axis I 0) inc

private theorem retract0 (b : I) : retract (0, b) = left (axis I 0) inc b :=
  (seam (axis I 0) inc b).symm

private theorem retractA (t a : I) : retract (t, inc a) = right (axis I 0) inc (t, a) :=
  rfl

private theorem moving_seam :
    right inc (atT moving 0) 0 = left inc (atT moving 0) 0 ∧
      right inc (atT moving 1) 0 = left inc (atT moving 1) 1 := by
  exact ⟨(seam inc (atT moving 0) 0).symm, (seam inc (atT moving 1) 0).symm⟩

-- At every time, run the real round-trip map on the pushout, not just an
-- endpoint. Its value must retain the original ordered composition.
private theorem round_value (t : I) (z : EndSpace inc moving ((Homeomorph.refl I) 0)) :
    round inc moving (Homeomorph.refl I) retract retract0 retractA
      unitInterval.symmHomeomorph (t, z) =
    retEnd inc moving (Homeomorph.refl I) retract retractA
      (sdr inc moving unitInterval.symmHomeomorph retract retract0 retractA
        (t, includeEnd inc moving ((Homeomorph.refl I) 0) z)) := rfl

private theorem round_fixes_old (t x : I) :
    round inc moving (Homeomorph.refl I) retract retract0 retractA
      unitInterval.symmHomeomorph (t, left inc (atT moving ((Homeomorph.refl I) 0)) x) =
      left inc (atT moving ((Homeomorph.refl I) 0)) x :=
  (round inc moving (Homeomorph.refl I) retract retract0 retractA
    unitInterval.symmHomeomorph).eq_fst t ⟨x, rfl⟩

end

end HigherToposTheory.AttachmentHomotopy.B46Regression
