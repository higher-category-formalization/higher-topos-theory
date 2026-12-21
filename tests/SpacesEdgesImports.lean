module

import HigherToposTheory

/-!
Import regression test for `HigherToposTheory.Chapter5.SpacesEdges`. This file is itself a
module, so it sees only what the root import exports. The comparison of `spacesEdge` with the
ordinary nerve edge, the bijection between maps of Kan complexes and edges of `spaces`, and the
edges of strict squares elaborate from the statements alone.
-/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace SpacesEdgesImportTests

example {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    (spacesEdge f).edge =
      ordinaryChainSimplex
        (ComposableArrows.mk₁ (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y)) :=
  spacesEdge_edge_eq f

example {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (e : SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y))) :
    spacesEdge ((spacesEdgeEquiv X Y).symm e) = e :=
  (spacesEdgeEquiv X Y).apply_symm_apply e

example {X Y Z : SSet.{u}} [X.KanComplex] [Y.KanComplex] [Z.KanComplex] (f : X ⟶ Y)
    (g : Y ⟶ Z) : spaces.{u}.δ 1 (spacesEdgeCompStruct f g).simplex = (spacesEdge (f ≫ g)).edge :=
  (spacesEdgeCompStruct f g).d₁

example : List Lean.Name :=
  [ ``HigherToposTheory.spacesEdge_edge_eq
  , ``HigherToposTheory.spacesEdge_edge_eq_ordinaryToSimplicialNerve
  , ``HigherToposTheory.spacesEdge_bijective
  , ``HigherToposTheory.spacesEdgeEquiv
  , ``HigherToposTheory.spacesEdgeEquiv_apply
  , ``HigherToposTheory.spacesEdge_id
  , ``HigherToposTheory.spacesEdgeCompStruct
  , ``HigherToposTheory.strictKanDiagramNerve_edge_eq_spacesEdge
  , ``HigherToposTheory.strictKanSquareNerve_edge₁_eq_spacesEdge
  , ``HigherToposTheory.strictKanSquareNerve_edge₂_eq_spacesEdge
  , ``HigherToposTheory.strictKanSquareNerve_edge₃_eq_spacesEdge
  , ``HigherToposTheory.strictKanSquareNerve_edge₄_eq_spacesEdge ]

end SpacesEdgesImportTests
