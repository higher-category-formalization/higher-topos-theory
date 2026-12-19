module

import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RelativeNerveUnstraighteningExamples

noncomputable section

private abbrev Point := (SimplicialObject.const Type).obj PUnit
private abbrev Two := (SimplicialObject.const Type).obj Bool

private def family : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (SSet.const true : Point ⟶ Two)

private def step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

private theorem family_kan (i : Fin 2) : (family.obj i).KanComplex := by
  fin_cases i
  · exact kanComplex_const _
  · exact kanComplex_const _

-- The arrow of the opposite enriched presheaf acts by the given map of spaces.
example :
    ((ordinaryOppositePresheaf family).action (op (1 : Fin 2)) (op (0 : Fin 2))).app (op ⦋0⦌)
      ⟨step.op, PUnit.unit⟩ = true := by
  exact ordinaryOppositePresheaf_action_app family 1 0 step PUnit.unit

example : rightFibrations (ordinaryOppositeUnstraightening family).hom :=
  (relativeNerveToCoherentUnstraightening_rightFibrations family family_kan).2

-- The comparison is over the actual indexing nerve in the opposite orientation.
example :
    (relativeNerveToCoherentUnstraightening family).left ≫ (ordinaryOppositeUnstraightening family).hom =
      SSet.opFunctor.map (relativeNerveProjection family) :=
  Over.w (relativeNerveToCoherentUnstraightening family)

-- The last-vertex fiber of the source still has the two original values.
example : SSet.op Two ≅ pullback (SSet.opFunctor.map (relativeNerveProjection family))
    (ordinaryOppositeNervePoint (1 : Fin 2)) :=
  ordinaryOppositeRelativeNerveFiberIso family 1

end

end RelativeNerveUnstraighteningExamples
