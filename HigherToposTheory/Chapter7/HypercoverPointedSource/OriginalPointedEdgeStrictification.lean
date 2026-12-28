module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedStrictifiedClass
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedTriangleStrictification
import all HigherToposTheory.Chapter5.AccessibleLocalizations

/-! An actual pointed edge has a strict comparison representative
whose exact based transport is recorded by its whole pointing track. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

private abbrev originalPointedEdgeProjected {A B : KanCat.{u}} {a : A.obj _⦋0⦌} {b : B.obj _⦋0⦌}
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b))) :
    Edge (spaces.ofKan A) (spaces.ofKan B) :=
  (e.map (simplicialUndercategoryProjection onePointSpaceVertex)).ofEq
    (underVertexOfEdge_proj (spacesEdgeOfHom (pointHom (Y := A) a)))
    (underVertexOfEdge_proj (spacesEdgeOfHom (pointHom (Y := B) b)))

private abbrev originalPointedEdgeKanMap {A B : KanCat.{u}} {a : A.obj _⦋0⦌} {b : B.obj _⦋0⦌}
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b))) : A ⟶ B :=
  spacesHom (originalPointedEdgeProjected e)

private abbrev originalPointedEdgeKanTriangle (e : pointedNerve.{u} _⦋1⦌) :=
  SSet.yonedaEquiv (pointedJoinedTriangle e)

private theorem originalPointedEdgeKanTriangle_faces {A B : KanCat.{u}} {a : A.obj _⦋0⦌} {b : B.obj _⦋0⦌}
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b))) :
    let T := originalPointedEdgeKanTriangle e.edge
    spaces.{u}.δ 0 T = (spacesEdgeOfHom (originalPointedEdgeKanMap e)).edge ∧
    spaces.{u}.δ 1 T = (spacesEdgeOfHom (pointHom (Y := B) b)).edge ∧
    spaces.{u}.δ 2 T = (spacesEdgeOfHom (pointHom (Y := A) a)).edge := by
  intro T
  have hb := congrArg SSet.yonedaEquiv (pointedJoinedTriangle_base e.edge)
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at hb
  have hpoint (i : Fin 2) {V : KanCat.{u}} (p : onePointSpace.{u} ⟶ V)
      (hp : pointedNerve.{u}.δ i e.edge = kanPointVertex p) :
      spaces.{u}.δ i.succ T = (spacesEdgeOfHom p).edge := by
    have h := congrArg SSet.yonedaEquiv (pointedJoinedTriangle_point e.edge i)
    rw [stdSimplex.yonedaEquiv_δ_comp, hp, classifiedUnderEdge_kanPoint, Equiv.apply_symm_apply] at h
    exact h
  exact ⟨hb.trans (congrArg Edge.edge (spacesEdgeOfHom_spacesHom (originalPointedEdgeProjected e))).symm,
    hpoint 0 _ e.tgt_eq, hpoint 1 _ e.src_eq⟩

private abbrev originalPointedEdgeInterval {A B : KanCat.{u}} {a : A.obj _⦋0⦌} {b : B.obj _⦋0⦌}
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b))) :=
  originalNativeInterval (originalPointedEdgeKanTriangle e.edge)
    (originalNativeTriangle_src _ _ (originalPointedEdgeKanTriangle_faces e).2.1)
    (originalNativeTriangle_tgt _ _ (originalPointedEdgeKanTriangle_faces e).1)

/-- Strictify the actual pointed edge. The checked class equality and
the full original track both use the same strict map. -/
theorem exists_originalPointedEdge_strictification {A B : KanCat.{u}} {a : A.obj _⦋0⦌} {b : B.obj _⦋0⦌}
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b))) :
    let f := originalPointedEdgeKanMap e
    ∃ (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b) (r : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj B.obj),
      stdSimplex.δ (1 : Fin 2) ≫ r = functionSpaceDiagramPoint g.hom ∧
      stdSimplex.δ (0 : Fin 2) ≫ r = functionSpaceDiagramPoint f.hom ∧
      r ≫ pointRestriction (B := B) a = originalPointedEdgeInterval e ∧
      originalEdgeClass (SSet.opObjEquiv.symm e.edge) =
        originalEdgeClass ((pointedKanComparison.{u}).app (op ⦋1⦌) (simplicialNerveEdge (ordinaryStrictArrow a b g hg)).edge) := by
  intro f
  let T := originalPointedEdgeKanTriangle e.edge
  obtain ⟨h₀, h₁, h₂⟩ := originalPointedEdgeKanTriangle_faces e
  obtain ⟨g, r, hg, hr₁, hr₀, hr, F, F₀, F₁, F₂⟩ :=
    exists_originalPointedTriangle_strictification a b f T h₀ h₁ h₂
  let m := liftKanMap (pointHom (Y := A) a)
  let p := liftKanMap (pointHom (Y := B) b)
  let u := raisedOppositeTriangle T
  let s := SSet.yonedaEquiv u
  have face (i : Fin 3) {x y : originalOppositeNerve.{u} _⦋0⦌} (k : Edge x y)
      (hk : stdSimplex.δ i ≫ u = SSet.yonedaEquiv.symm k.edge) :
      originalOppositeNerve.{u}.δ i s = k.edge :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hk).trans (Equiv.apply_symm_apply _ _))
  let W : Edge.CompStruct (simplicialNerveEdge (liftKanMap f)) (simplicialNerveEdge m) (simplicialNerveEdge p) :=
    ⟨s, face 2 _ (raisedOppositeTriangle_face T 2 f h₀),
      face 0 _ (raisedOppositeTriangle_face T 0 (pointHom (Y := A) a) h₂),
      face 1 _ (raisedOppositeTriangle_face T 1 (pointHom (Y := B) b) h₁)⟩
  have hW : SSet.yonedaEquiv.symm W.simplex = u := Equiv.symm_apply_apply _ _
  exact ⟨g, hg, r, hr₁, hr₀, hr, originalPointedStrictifiedClass a b f g hg
    e.edge W hW F (F₀.trans hW.symm) F₁ F₂⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
