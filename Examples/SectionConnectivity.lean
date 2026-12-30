module

import HigherToposTheory.Chapter6.ConnectiveMorphisms
import all Examples.ConnectiveMorphisms
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Connectivity of a morphism and of a section: pointed spaces

HTT Proposition 6.5.1.20 for the projection `p : Y ⟶ pt` of a pointed Kan complex, with the base
point `s : pt ⟶ Y` as section. For every degree `m`, including `-1` and `∞`, the projection is
`(m + 1)`-connective if and only if the base point is `m`-connective.

1. `Y = B(ℤ/2)`. The base point is an effective epimorphism, so the projection is `1`-connective.
2. `Y` is the discrete space with two points. The inclusion of a point is not an effective
   epimorphism. So the projection is neither `1`-connective nor `∞`-connective, although it is
   `0`-connective like every morphism with a section.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms
open scoped Simplicial

namespace HigherToposTheory.Examples.SectionConnectivity

section Pointed

variable {Y : SSet.{0}} [Y.KanComplex] (s : pt ⟶ Y)

/-- The base point is a section of the projection to the point. -/
theorem isSection : homMk (spacesEdge s) ≫ homMk (spacesEdge (toPt Y)) = 𝟙 _ := by
  rw [comp_eq, HomotopyCategory.homMk_id]

/-- **HTT Proposition 6.5.1.20** for a pointed space. -/
theorem isNConnective_toPt_iff (m : WithBot (WithTop ℕ)) :
    IsNConnective (Order.succ m) (spacesEdge (toPt Y)) ↔
      IsNConnective m (spacesEdge s) :=
  spacesAmbient.isNConnective_iff_of_section (isSection s) m

end Pointed

-- `B(ℤ/2)` is `1`-connective over the point, because its base point is an effective epimorphism.
example : IsNConnective 1 (spacesEdge (toPt B2)) :=
  (spacesAmbient.isNConnective_succ_iff_of_section (isSection basepoint) 0).2
    ((isNConnective_zero_iff _).2 isEffectiveEpimorphism_basepoint)

-- The discrete space with two points is `0`-connective over the point, but neither `1`-connective
-- nor `∞`-connective, because the inclusion of a point is not an effective epimorphism.
example : IsNConnective 0 (spacesEdge (toPt discBool)) ∧
    ¬ IsNConnective 1 (spacesEdge (toPt discBool)) ∧
      ¬ IsNConnective ⊤ (spacesEdge (toPt discBool)) := by
  have hs : ¬ IsNConnective 0 (spacesEdge inlBool) :=
    fun h ↦ not_isEffectiveEpimorphism_inlBool ((isNConnective_zero_iff _).1 h)
  refine ⟨spacesAmbient.isNConnective_zero_of_section (isSection inlBool),
    fun h ↦ hs ((spacesAmbient.isNConnective_succ_iff_of_section (isSection inlBool) 0).1 h),
    fun h ↦ hs ?_⟩
  exact ((spacesAmbient.isNConnective_top_iff_of_section (isSection inlBool)).1 h).mono le_top

end HigherToposTheory.Examples.SectionConnectivity
