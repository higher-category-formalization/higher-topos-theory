module

import HigherToposTheory.Chapter5.CompactPushouts
import HigherToposTheory.Chapter5.CompactSmallColimits

open HigherToposTheory

example : List Lean.Name :=
  [``compactTestCone_eq_printedCorepresentable,
   ``isKappaCompactObject_iff_undercategoryConeComparison,
   ``fatDiagramDiagonalIso,
   ``colimitUndercategoryToDiagram,
   ``colimitUndercategoryToApex,
   ``IsColimitDiagram.isKappaCompactObject_pushout,
   ``IsColimitDiagram.isKappaCompactObject_of_isKappaCompactDiagramPoint,
   ``IsColimitDiagram.isKappaCompactObject_of_vertexwise,
   ``IsColimitDiagram.isKappaCompactObject_and_lift_of_vertexwise,
   ``IsColimitDiagram.lift_to_kappaCompactObjectSubcategory]
