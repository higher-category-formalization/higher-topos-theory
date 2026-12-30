module

import HigherToposTheory.Chapter4.OrdinaryIdempotentCompleteness
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
Witnesses and a negative control for the comparison of idempotent completeness of an ordinary
category with idempotent completeness of its nerve (HTT §4.4.5, the paragraphs before
Example 4.4.5.1).

* **Positive.** `Type u` has equalizers, so it is idempotent complete and so is its nerve, which
  lies in `SSet.{u + 1}`.
* **Positive, one idempotent.** In the walking retract `R` of Definition 4.4.5.2 the idempotent
  `e` is the idempotent of the retract `Y` of `X`, so its idempotent `Idem ⟶ Idem⁺` is effective.
* **Negative.** The walking idempotent is not idempotent complete: its only object is `X`, and a
  splitting `e = r ≫ i` with `i ≫ r = 𝟙` through `X` forces `e = 𝟙`. So `Idem`, its nerve, is
  not idempotent complete, and the hypothesis on the category cannot be dropped.
-/

universe u

open CategoryTheory Limits
open HigherToposTheory
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)

/-- The category of types is idempotent complete, since it has equalizers. -/
example : CategoryTheory.IsIdempotentComplete (Type u) :=
  isIdempotentComplete_of_hasEqualizers

/-- The nerve of the category of types is idempotent complete. -/
example : HigherToposTheory.IsIdempotentComplete (nerve (Type u) : SSet.{u + 1}) :=
  isIdempotentComplete_nerve_of_hasEqualizers

/-- The object `Y` of the walking retract is a retract of `X`. -/
def walkingRetractRetract : Retract (WalkingRetract.Y : WalkingRetract) WalkingRetract.X where
  i := WalkingRetract.i.{u}
  r := WalkingRetract.r.{u}
  retract := WalkingRetract.i_comp_r

/-- The idempotent `e` of the walking retract gives an effective idempotent of `Idem⁺`. -/
example : (nerveIdempotent (A := WalkingRetract) WalkingRetract.e.{u}
    WalkingRetract.e_comp_e).IsEffective :=
  (isEffective_nerveIdempotent_iff _ _).2 ⟨_, walkingRetractRetract.{u}, rfl⟩

/-- The walking idempotent is not idempotent complete. -/
theorem not_isIdempotentComplete_walkingIdempotent :
    ¬ CategoryTheory.IsIdempotentComplete WalkingIdempotent.{u} := by
  intro h
  let x₀ : WalkingIdempotent.{u} := SingleObj.star _
  let e : x₀ ⟶ x₀ := ULift.up WalkingIdempotentEnd.idempotent
  obtain ⟨Y, ⟨i, r, hir⟩, he⟩ :=
    isIdempotentComplete_iff_forall_exists_retract.1 h x₀ e rfl
  have down : ∀ {f g : ULift.{u} WalkingIdempotentEnd}, f = g → f.down = g.down :=
    fun h ↦ congrArg ULift.down h
  rcases i with ⟨_ | _⟩ <;> rcases r with ⟨_ | _⟩
  · exact WalkingIdempotentEnd.noConfusion (down he)
  · exact WalkingIdempotentEnd.noConfusion (down hir)
  · exact WalkingIdempotentEnd.noConfusion (down hir)
  · exact WalkingIdempotentEnd.noConfusion (down hir)

/-- The simplicial set `Idem` is not idempotent complete. -/
theorem not_isIdempotentComplete_idem :
    ¬ HigherToposTheory.IsIdempotentComplete (Idem : SSet.{u}) := fun h ↦
  not_isIdempotentComplete_walkingIdempotent.{u}
    ((isIdempotentComplete_nerve_iff (A := WalkingIdempotent.{u})).1 h)
