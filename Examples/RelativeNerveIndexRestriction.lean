module

import HigherToposTheory.Chapter3.RelativeNerveIndexRestriction
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

namespace RelativeNerveIndexRestrictionExamples

noncomputable section

private abbrev constantSSet := SimplicialObject.const Type

private def family : Fin 3 ⥤ SSet.{0} :=
  ComposableArrows.mk₂
    (SSet.const true : constantSSet.obj PUnit ⟶ constantSSet.obj Bool)
    (constantSSet.map (↾Bool.not : Bool ⟶ Bool))

private theorem family_kan (i : Fin 3) : (family.obj i).KanComplex := by
  fin_cases i
  · exact kanComplex_const _
  · exact kanComplex_const _
  · exact kanComplex_const _

-- The reindexing includes the first and last vertices, so the new arrow
-- is the composite of the two arrows of the original diagram.
private def skipMiddle : Fin 2 ⥤ Fin 3 :=
  ComposableArrows.mk₁ (homOfLE (show (0 : Fin 3) ≤ 2 from by decide))

example :
    (relativeNerveToCoherentUnstraightening (skipMiddle ⋙ family)).left ≫
        ordinaryOppositeUnstraighteningReindex skipMiddle family =
      opFunctor.map (relativeNerveReindex skipMiddle family) ≫
        (relativeNerveToCoherentUnstraightening family).left :=
  relativeNerveToCoherentUnstraightening_reindex skipMiddle family

example :
    simplicialGeometricWeakEquivalences (ordinaryOppositeUnstraighteningReindex skipMiddle family) ↔
      simplicialGeometricWeakEquivalences (opFunctor.map (relativeNerveReindex skipMiddle family)) :=
  geometricWeakEquivalence_ordinaryOppositeUnstraighteningReindex_iff skipMiddle family family_kan

end

end RelativeNerveIndexRestrictionExamples
