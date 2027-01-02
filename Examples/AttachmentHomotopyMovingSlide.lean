module

import HigherToposTheory.Chapter1.AttachmentHomotopyInvariance

open CategoryTheory HigherToposTheory.AttachmentHomotopy
open scoped unitInterval

namespace A62AttachmentHomotopyMoving

noncomputable section

-- The actual old underlying formula, not merely a pointwise-equivalent path.
theorem mix_real_formula (s t u : I) :
    (mixI s t u : ℝ) = (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * (u : ℝ) := rfl

example (t u : I) : mixI 0 t u = t := mixI_zero t u
example (t u : I) : mixI 1 t u = u := mixI_one t u

-- Empty attaching boundary: the genuine U pushout has the old interval.
-- The given cylinder retraction fixes the bottom and the side condition is vacuous.
private abbrev E := PEmpty.{1}
local instance : TopologicalSpace E := ⊥

private def incl : C(E, I) := ⟨fun _ ↦ 0, continuous_const⟩
private def r : C(I × I, U incl) :=
  ⟨fun z ↦ left (axis E 0) incl z.2,
    (left (axis E 0) incl).continuous.comp continuous_snd⟩
private def e : I ≃ₜ I := Homeomorph.refl I

private theorem r_side (t : I) (a : E) :
    r (t, incl a) = right (axis E 0) incl (t, a) := nomatch a

private theorem R_formula (t b : I) : R incl e r (t, b) = (0, b) := by
  simp [R, flipT, incU, r, e, axis]

-- Same actual attachment slide as the producer, keeping both coordinates.
theorem slide_formula (s t b : I) :
    slide incl e r (s, t, b) = (mixI s t 0, b) := by
  change (mixI s t (R incl e r (t, b)).1,
    (R incl e r (e (s * e.symm t), b)).2) = (mixI s t 0, b)
  rw [R_formula, R_formula]

theorem slide_actual_zero (t b : I) : slide incl e r (0, t, b) = (t, b) :=
  slide_zero incl e r (fun _ ↦ rfl) (t, b)

theorem slide_actual_one (t b : I) : slide incl e r (1, t, b) = (0, b) := by
  rw [slide_formula, mixI_one]

private def half : I :=
  ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩

theorem slide_actual_midpoint (b : I) : slide incl e r (half, 1, b) = (half, b) := by
  have hh : mixI half 1 0 = half := Subtype.ext (by
    change (1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 0 = 1 / 2
    norm_num)
  rw [slide_formula, hh]

-- A false constant-slide proposal is detected at the same interior parameter.
theorem slide_moving_ne : slide incl e r (half, 1, 0) ≠ slide incl e r (half, 0, 0) := by
  rw [slide_actual_midpoint, slide_formula, mixI_same]
  intro h
  have h' := congrArg (fun z : I × I ↦ (z.1 : ℝ)) h
  change (1 / 2 : ℝ) = 0 at h'
  norm_num at h'

end

end A62AttachmentHomotopyMoving
