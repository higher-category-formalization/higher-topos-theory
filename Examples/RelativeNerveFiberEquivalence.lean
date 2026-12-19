module

import HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RelativeNerveFiberEquivalenceExamples

noncomputable section

private abbrev Point := (SimplicialObject.const Type).obj PUnit
private abbrev Two := (SimplicialObject.const Type).obj Bool

private def family : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (SSet.const true : Point ⟶ Two)

private theorem family_kan (i : Fin 2) : (family.obj i).KanComplex := by
  fin_cases i
  · exact kanComplex_const _
  · exact kanComplex_const _

-- The first stage is a point and the second has two different vertices.
-- The actual map of right fibrations has a homotopy inverse over the base.
example : HasSimplicialHomotopyInverseOver (relativeNerveToCoherentUnstraightening family) :=
  relativeNerveToCoherentUnstraightening_homotopyInverseOver family family_kan

-- At the two-point stage, the strict fiber map agrees with the map obtained
-- by transposing the Book's Q maximum projection.
example :
    relativeNerveCoherentFiberMap family 1 ≫ (ordinaryOppositeUnstraighteningFiberSingularIso family 1).hom =
      (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app (SSet.op Two) :=
  relativeNerveCoherentFiberMap_eq_projectionMate family 1

end

end RelativeNerveFiberEquivalenceExamples
