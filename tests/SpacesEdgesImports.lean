module

import HigherToposTheory

/-!
Import regression test for `HigherToposTheory.Chapter5.SpacesEdges`. This file is itself a
module, so it sees only what the root import exports. The `2`-simplex `spacesEdgeCompStruct` and
the equivalence `spacesEdgeEquiv` are exposed: the simplex unfolds to the ordinary nerve simplex
of the composable pair, and the equivalence unfolds to `spacesEdge` and `spacesEdgeMap`.
-/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace SpacesEdgesImportTests

example {X Y Z : SSet.{u}} [X.KanComplex] [Y.KanComplex] [Z.KanComplex] (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (spacesEdgeCompStruct f g).simplex =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) (ComposableArrows.mk₂
        (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y)
        (ObjectProperty.homMk g : KanCat.of Y ⟶ KanCat.of Z)) :=
  rfl

example {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (e : SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y))) :
    (spacesEdgeEquiv X Y).symm e = spacesEdgeMap e :=
  rfl

example : List Lean.Name :=
  [ ``HigherToposTheory.spacesEdge_edge_eq
  , ``HigherToposTheory.spacesEdge_edge_eq_ordinaryToSimplicialNerve
  , ``HigherToposTheory.spacesEdgeMap
  , ``HigherToposTheory.spacesEdge_spacesEdgeMap
  , ``HigherToposTheory.spacesEdgeMap_spacesEdge
  , ``HigherToposTheory.spacesEdgeEquiv
  , ``HigherToposTheory.spacesEdgeEquiv_apply
  , ``HigherToposTheory.spacesEdgeEquiv_symm_apply
  , ``HigherToposTheory.spacesEdge_bijective
  , ``HigherToposTheory.spacesEdge_id
  , ``HigherToposTheory.spacesEdgeCompStruct
  , ``HigherToposTheory.strictKanDiagramNerve_edge_eq_spacesEdge
  , ``HigherToposTheory.strictKanSquareNerve_edge₁_eq_spacesEdge
  , ``HigherToposTheory.strictKanSquareNerve_edge₂_eq_spacesEdge
  , ``HigherToposTheory.strictKanSquareNerve_edge₃_eq_spacesEdge
  , ``HigherToposTheory.strictKanSquareNerve_edge₄_eq_spacesEdge ]

end SpacesEdgesImportTests
