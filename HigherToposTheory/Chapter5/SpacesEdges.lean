module

public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import HigherToposTheory.Chapter5.TruncatedMorphisms

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.SpacesEdgeTransport

/-!
# Edges of the ∞-category of spaces

An edge of the simplicial nerve of a simplicial category from `X` to `Y` amounts to a vertex of
the Hom simplicial set from `X` to `Y`. This is the low-dimensional description of the nerve of
HTT Definition 1.1.5.5 on
[printed p. 23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=41) (April 9, 2017). For
the ∞-category `spaces` of Kan complexes these vertices are the maps of Kan complexes.

The Book's `spacesEdge f` turns a map `f` of Kan complexes into an edge of `spaces` through the
comparison of the internal hom with the right mapping space (Remark 5.5.6.9 is stated with
it). Strict diagrams of Kan complexes enter `spaces` through the ordinary nerve of `KanCat`
instead (`ordinaryToSimplicialNerve`, `strictKanDiagramNerve`). This file packages the agreement
between the two via `Chapter1/SpacesComponents` (`spacesHom`, `spacesEdgeOfHom`) and
`Chapter5/SpacesEdgeTransport` (`spacesEdge_eq_spacesEdgeOfHom`):

* `spacesEdge_edge_eq`: `spacesEdge f` is the ordinary nerve edge of `f`, whose enriched Hom map
  is constant at `f`.
* `spacesEdgeEquiv`, `spacesEdge_bijective`: every edge of `spaces` from `X` to `Y` is
  `spacesEdge` of exactly one map `X ⟶ Y`, namely `spacesEdgeMap` of the edge.
* `spacesEdge_id`, `spacesEdgeCompStruct`: `spacesEdge` of an identity is the degenerate edge,
  and a composable pair of maps gives a `2`-simplex of `spaces` with edges `spacesEdge f`,
  `spacesEdge g` and `spacesEdge (f ≫ g)`.
* `strictKanDiagramNerve_edge_eq_spacesEdge` and `strictKanSquareNerve_edge₁_eq_spacesEdge`
  with its siblings: the edges of the nerve of a strict diagram, and of a commutative square,
  of Kan complexes are the `spacesEdge` of its maps.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- **Edges of spaces from maps of Kan complexes are strict nerve edges.** The edge `spacesEdge f`
of `spaces` given by a map `f` of Kan complexes, defined through the comparison of the lifted
internal hom with the right mapping space, is the edge of the ordinary nerve of `KanCat` at `f`:
its enriched Hom map is constant at `f`. -/
theorem spacesEdge_edge_eq {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    (spacesEdge f).edge =
      ordinaryChainSimplex
        (ComposableArrows.mk₁ (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y)) :=
  congrArg SSet.Edge.edge (spacesEdge_eq_spacesEdgeOfHom f)

/-- `spacesEdge_edge_eq` with the edge written through the map from the ordinary nerve of
`KanCat` to `spaces`. -/
theorem spacesEdge_edge_eq_ordinaryToSimplicialNerve {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) :
    (spacesEdge f).edge = (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y)) :=
  spacesEdge_edge_eq f

/-- The map of Kan complexes underlying an edge of `spaces`. It inverts `spacesEdge`
(`spacesEdge_spacesEdgeMap`, `spacesEdgeMap_spacesEdge`). -/
def spacesEdgeMap {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (e : SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y))) : X ⟶ Y :=
  (spacesHom e).hom

/-- Every edge of `spaces` between Kan complexes is `spacesEdge` of its underlying map. -/
theorem spacesEdge_spacesEdgeMap {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (e : SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y))) :
    spacesEdge (spacesEdgeMap e) = e :=
  (spacesEdge_eq_spacesEdgeOfHom (spacesEdgeMap e)).trans (spacesEdgeOfHom_spacesHom e)

/-- The underlying map of `spacesEdge f` is `f`. -/
theorem spacesEdgeMap_spacesEdge {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    spacesEdgeMap (spacesEdge f) = f :=
  congrArg (fun φ : KanCat.of X ⟶ KanCat.of Y ↦ φ.hom)
    ((congrArg spacesHom (spacesEdge_eq_spacesEdgeOfHom f)).trans (spacesHom_spacesEdgeOfHom _))

/-- **Edges of spaces are maps of Kan complexes.** The edges of `spaces` from `X` to `Y` are the
maps `X ⟶ Y`, through `spacesEdge`, with inverse `spacesEdgeMap`. -/
@[expose]
def spacesEdgeEquiv (X Y : SSet.{u}) [X.KanComplex] [Y.KanComplex] :
    (X ⟶ Y) ≃ SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y)) where
  toFun := spacesEdge
  invFun := spacesEdgeMap
  left_inv := spacesEdgeMap_spacesEdge
  right_inv := spacesEdge_spacesEdgeMap

@[simp]
theorem spacesEdgeEquiv_apply {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    spacesEdgeEquiv X Y f = spacesEdge f :=
  rfl

@[simp]
theorem spacesEdgeEquiv_symm_apply {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (e : SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y))) :
    (spacesEdgeEquiv X Y).symm e = spacesEdgeMap e :=
  rfl

/-- Every edge of `spaces` from `X` to `Y` is `spacesEdge` of exactly one map `X ⟶ Y`. -/
theorem spacesEdge_bijective (X Y : SSet.{u}) [X.KanComplex] [Y.KanComplex] :
    Function.Bijective (spacesEdge : (X ⟶ Y) → SSet.Edge _ _) :=
  (spacesEdgeEquiv X Y).bijective

/-- `spacesEdge` of an identity is the degenerate edge. -/
theorem spacesEdge_id (X : SSet.{u}) [X.KanComplex] :
    spacesEdge (𝟙 X) = SSet.Edge.id (spaces.ofKan (KanCat.of X)) := by
  apply SSet.Edge.ext
  rw [spacesEdge_edge_eq, SSet.Edge.id_edge]
  have hv : (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (KanCat.of X)) = spaces.ofKan (KanCat.of X) :=
    spaces.vertexEquiv.injective rfl
  have hnat := NatTrans.naturality_apply (ordinaryToSimplicialNerve KanCat.{u})
    (SimplexCategory.σ (0 : Fin 1)).op (ComposableArrows.mk₀ (KanCat.of X))
  rw [hv] at hnat
  refine Eq.trans ?_ hnat
  change _ = ordinaryChainSimplex _
  congr 1
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- The ordinary nerve simplex of a composable pair of maps of Kan complexes, a `2`-simplex of
`spaces` with edges `spacesEdge f`, `spacesEdge g` and `spacesEdge (f ≫ g)`. -/
@[expose]
def spacesEdgeCompStruct {X Y Z : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    [Z.KanComplex] (f : X ⟶ Y) (g : Y ⟶ Z) :
    (spacesEdge f).CompStruct (spacesEdge g) (spacesEdge (f ≫ g)) := by
  let c : ComposableArrows KanCat.{u} 2 := ComposableArrows.mk₂
    (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y)
    (ObjectProperty.homMk g : KanCat.of Y ⟶ KanCat.of Z)
  have hface (i : Fin 3) (c' : ComposableArrows KanCat.{u} 1)
      (hc : (nerve KanCat.{u}).δ i c = c') :
      spaces.{u}.δ i ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) c) =
        ordinaryChainSimplex c' := by
    rw [← hc]
    exact (NatTrans.naturality_apply (ordinaryToSimplicialNerve KanCat.{u})
      (SimplexCategory.δ i).op c).symm
  refine SSet.Edge.CompStruct.mk ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) c)
    ?_ ?_ ?_
  · rw [spacesEdge_edge_eq]
    exact hface 2 _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  · rw [spacesEdge_edge_eq]
    exact hface 0 _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  · rw [spacesEdge_edge_eq]
    exact hface 1 _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- The nerve of a strict diagram of Kan complexes takes the edge of an arrow `φ` to
`spacesEdge` of the map `F.map φ`. -/
theorem strictKanDiagramNerve_edge_eq_spacesEdge {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) {a b : C} (φ : a ⟶ b) :
    (strictKanDiagramNerve F hF).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ φ)) =
      (@spacesEdge _ _ (hF a) (hF b) (F.map φ)).edge := by
  let := hF a
  let := hF b
  rw [spacesEdge_edge_eq]
  change ordinaryChainSimplex (ComposableArrows.mk₁ φ ⋙ strictKanDiagram F hF) = _
  congr 1
  exact ComposableArrows.ext₁ rfl rfl rfl

section StrictSquare

variable {P A B S : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
  (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S) (w : fst ≫ f = snd ≫ g)

/-- The edge of the square of a commutative square of Kan complexes from `(0, 0)` to `(1, 0)`
is `spacesEdge fst`. -/
theorem strictKanSquareNerve_edge₁_eq_spacesEdge :
    (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
        (squareTensorEdge 0 0 1 0 (by decide) (by decide)) = (spacesEdge fst).edge := by
  rw [strictKanSquareNerve_edge₁ _ _ _ _ _ (homOfLE (ULift.up_le.2 (by decide))),
    strictKanDiagramNerve_edge_eq_spacesEdge, strictSquareDiagram_map₁]
  rfl

/-- The edge of the square from `(0, 0)` to `(0, 1)` is `spacesEdge snd`. -/
theorem strictKanSquareNerve_edge₂_eq_spacesEdge :
    (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
        (squareTensorEdge 0 0 0 1 (by decide) (by decide)) = (spacesEdge snd).edge := by
  rw [strictKanSquareNerve_edge₂ _ _ _ _ _ (homOfLE (ULift.up_le.2 (by decide))),
    strictKanDiagramNerve_edge_eq_spacesEdge, strictSquareDiagram_map₂]
  rfl

/-- The edge of the square from `(1, 0)` to `(1, 1)` is `spacesEdge f`. -/
theorem strictKanSquareNerve_edge₃_eq_spacesEdge :
    (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
        (squareTensorEdge 1 0 1 1 (by decide) (by decide)) = (spacesEdge f).edge := by
  rw [strictKanSquareNerve_edge₃ _ _ _ _ _ (homOfLE (ULift.up_le.2 (by decide))),
    strictKanDiagramNerve_edge_eq_spacesEdge, strictSquareDiagram_map₃]
  rfl

/-- The edge of the square from `(0, 1)` to `(1, 1)` is `spacesEdge g`. -/
theorem strictKanSquareNerve_edge₄_eq_spacesEdge :
    (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
        (squareTensorEdge 0 1 1 1 (by decide) (by decide)) = (spacesEdge g).edge := by
  rw [strictKanSquareNerve_edge₄ _ _ _ _ _ (homOfLE (ULift.up_le.2 (by decide))),
    strictKanDiagramNerve_edge_eq_spacesEdge, strictSquareDiagram_map₄]
  rfl

end StrictSquare

end

end HigherToposTheory
