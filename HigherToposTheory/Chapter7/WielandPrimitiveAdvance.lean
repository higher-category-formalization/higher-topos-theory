module

public import HigherToposTheory.Chapter7.WielandPrimitivePrevious
import HigherToposTheory.Chapter7.WielandPrimitiveSolve

/-! # Extending a natural primitive by one input degree -/

public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet
namespace HigherToposTheory.WielandTower.FourOp.Primitive

variable {k : ℕ}

/-- Correct the boundary in input degree `i` without changing any earlier component.
The correction is supported in degree `i`, so its source differential contributes
nothing in that degree. -/
theorem advanceOfLocal {z : Raw k} (hz : Natural z) (hc : LocalFill z)
    (i : ℕ) (s : State z i) :
    ∃ t : State z (i+1), ∀ m j, j < i → t.val m j = s.val m j := by
  let r := z - bd s.val
  have hr : Natural r := by
    intro m l f j
    simp only [r, Pi.sub_apply, Preadditive.comp_sub, Preadditive.sub_comp,
      hz f j, bd_natural s.property.1 f j]
  obtain ⟨u, hu, eu⟩ := hc s.val i s.property.2 hr
  let v : Raw (k+1) := fun m j => if e : j = i then e.symm ▸ u m else 0
  have vn : Natural v := by
    intro m l f j
    by_cases h : j = i
    · subst j
      simpa only [v, dite_eq_left rfl] using hu f
    · simp only [v, dite_eq_right h, comp_zero, zero_comp]
  have vl (m) : lower v m i = 0 := by
    cases i with
    | zero => rfl
    | succ j => simp only [lower, v, dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self j)),
        zero_comp, comp_zero]
  refine ⟨⟨s.val + v, ?_, ?_⟩, ?_⟩
  · intro m l f j
    simp only [Pi.add_apply, Preadditive.comp_add, Preadditive.add_comp, s.property.1 f j, vn f j]
  · intro m j e
    obtain rfl := Nat.succ.inj e
    have a : bd (s.val + v) = bd s.val + bd v := map_add (bdLinear k) _ _
    have b : bd v m i = r m i := by
      rw [bd, vl, add_zero]
      simpa only [v, dite_eq_left rfl] using eu m
    rw [a, Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply, b]
    simp only [r, Pi.sub_apply, add_sub_cancel, sub_self]
  · intro m j hj
    change (s.val + v) m j = _
    simp only [Pi.add_apply, v, dite_eq_right (Nat.ne_of_lt hj), add_zero]

/-- In positive degree the cycle equation supplies the local correction. -/
theorem advance {z : Raw (k+1)} (hz : Natural z) (hc : bd z = 0)
    (i : ℕ) (s : State z i) :
    ∃ t : State z (i+1), ∀ m j, j < i → t.val m j = s.val m j :=
  advanceOfLocal hz (fun h j hp hr => solve _ hr (residual_closed z hc h) j hp) i s

end HigherToposTheory.WielandTower.FourOp.Primitive
