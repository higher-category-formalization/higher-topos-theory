module

import HigherToposTheory.Chapter2.NervePointSlicePostcomposition

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

namespace NervePointSlicePostcompositionExamples

noncomputable section

private abbrev A := HigherToposTheory.KanCat.of ((SimplicialObject.const (Type 0)).obj PUnit)
private abbrev B := HigherToposTheory.KanCat.of ((SimplicialObject.const (Type 0)).obj Bool)

private def start : A ⟶ B := ObjectProperty.homMk (SSet.const false)
private def finish : A ⟶ B := ObjectProperty.homMk (SSet.const true)
private def toTrue : B ⟶ B := ObjectProperty.homMk (SSet.const true)

-- The two maps out of the point have different values at its unique vertex.
example : start ≠ finish := by
  intro h
  have e := congrArg (fun (f : A ⟶ B) ↦ f.hom.app (op ⦋0⦌) PUnit.unit) h
  exact Bool.false_ne_true e

-- The universe of Kan objects is higher than the universe of their simplicial homs.
-- In its actual point slice the map sends the false vertex to the true vertex.
example :
    (nervePointSlicePostcomp toTrue).app (op ⦋0⦌) (nervePointSliceArrowVertex start) =
      nervePointSliceArrowVertex finish := by
  rw [nervePointSlicePostcomp_arrowVertex]
  congr 1

end

end NervePointSlicePostcompositionExamples
