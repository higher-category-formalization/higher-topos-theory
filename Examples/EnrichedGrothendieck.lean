module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGrothendieck
import HigherToposTheory.Chapter3.EnrichedModel.KanEnrichedWeakEquivalence
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# The Grothendieck construction of the inclusion of the source into `[1]`

The diagram `p : Fin 2 ⥤ Cat_S` sends `0` to the point, `1` to the simplicial walking arrow
`[1]`, and `0 ≤ 1` to the inclusion of the source. Its Grothendieck construction has the three
objects `(0, ∗)`, `(1, s)` and `(1, t)`. The stage over `0` has only `(0, ∗)`, so the stages
move. The functor `π_1` sends `(0, ∗)` to `s`. The member of `W(p)` from `(0, ∗)` to `(1, s)`
goes to the identity of `s`.
-/

open CategoryTheory Limits MonoidalCategory
open HigherToposTheory HigherToposTheory.EnrichedModel

attribute [local instance] enrichedCategory

noncomputable section

namespace EnrichedGrothendieckExamples

private abbrev V := SSet.{0}

private abbrev interval : EnrichedCat.{0,1,0} V := walkingArrow (𝟙_ V)

/-- The diagram `0 ↦ ∗`, `1 ↦ [1]`, with the inclusion of the source. -/
private def p : Fin 2 ⥤ EnrichedCat.{0,1,0} V :=
  ComposableArrows.mk₁ (selectObject V (WalkingArrow.Obj.source : WalkingArrow.Obj (𝟙_ V)) :
    point.{0} V ⟶ interval)

/-- The object `(0, ∗)`. -/
private def star : GrothObj p := ⟨0, (PUnit.unit : PUnit.{1})⟩

/-- The object `(1, t)`. -/
private def tgt : GrothObj p := ⟨1, (WalkingArrow.Obj.target : WalkingArrow.Obj (𝟙_ V))⟩

/-- The transition functor sends `∗` to the source `s`. -/
example : (p.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).obj star.2 =
    (WalkingArrow.Obj.source : WalkingArrow.Obj (𝟙_ V)) := rfl

/-- `Map((0, ∗), (1, t)) = Map_{[1]}(s, t)`, the unit. -/
example : grothHom p star tgt = 𝟙_ V := grothHom_of_le (by decide)

/-- `Map((1, t), (0, ∗))` is initial. -/
example : IsInitial (grothHom p tgt star) := grothHomIsInitial (by decide)

/-- The stage over `0` misses `(1, t)`, so the stages move. -/
example : ¬ Function.Surjective ((grothFiltration p).stageι 0).obj := by
  rintro hs
  obtain ⟨x, hx⟩ := hs (show groth p from tgt)
  have h := (grothFiltration p).rank_stageVal_le x
  change ((grothFiltration p).stageVal x).1 ≤ 0 at h
  change (grothFiltration p).stageVal x = tgt at hx
  rw [hx] at h
  exact absurd h (by decide)

/-- `π_1` sends `(0, ∗)` to `s` and `(1, t)` to `t`. -/
example : (grothProj p 1).obj ((grothFiltration p).stageMk (show groth p from star)
      (by decide)) = (WalkingArrow.Obj.source : WalkingArrow.Obj (𝟙_ V)) ∧
    (grothProj p 1).obj ((grothFiltration p).stageMk (show groth p from tgt) le_rfl) =
      (WalkingArrow.Obj.target : WalkingArrow.Obj (𝟙_ V)) := by
  constructor
  · rfl
  · change (p.map (𝟙 (1 : Fin 2))).obj _ = _
    rw [p.map_id]
    rfl

/-- The member of `W(p)` from `(0, ∗)` to `(1, s)` goes to the identity of `s` under `π_1`. -/
example : (grothFiltration p).stageFamily (grothW p) 1
      ⟨⟨(star, 1), by decide⟩, fun x ↦ by cases x <;> decide⟩ ≫ grothProj p 1 =
    identityEdge (WalkingArrow.Obj.source : WalkingArrow.Obj (𝟙_ V)) :=
  grothW_proj 1 _

/-- `π_1` is a retraction of the section `C ↦ (1, C)`. -/
example : grothSection p 1 ≫ grothProj p 1 = 𝟙 interval := grothSection_grothProj 1

end EnrichedGrothendieckExamples
