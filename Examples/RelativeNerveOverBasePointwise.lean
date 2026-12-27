module

import HigherToposTheory.Chapter4.RelativeNerveOverBasePointwise
import Examples.CompactArrowPointComma

/-! The nonconstant empty-to-point pointed family maps to the identity family
of the same walking-arrow site. Its actual relative nerve projects by a left
fibration over the whole site and the independent walking-arrow index. -/

open CategoryTheory Limits SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

example :
    let C := (Δ[1] : SSet.{1})
    let p := pullback.snd pointedSpacesProjection baseChange
    let u := (show Monotone (ULift.down : ULift.{1} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor
    let F : ULift.{1} (Fin 2) ⥤ Over C := u ⋙ ComposableArrows.mk₁ (Over.mkIdTerminal.from (Over.mk p))
    leftFibrations (relativeNerveOverProjection F) := by
  intro C p u F
  apply leftFibrations_relativeNerveOverProjection_of_pointwise F
  rintro ⟨j⟩
  fin_cases j
  · exact leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection baseChange)
      leftFibrations_pointedSpacesProjection
  · exact leftFibrations.id_mem C
