module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedStrictEdgeClass

/-! The represented pointed-sphere action agrees with the original
based map given by the full-track strictification. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 155000
set_option maxRecDepth 1600

/-- A strictly based map realizing the pointed edge class computes the
action of this exact edge on the original represented spheres. -/
theorem originalPointedSphereHomAction {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b)))
    (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b)
    (h : originalEdgeClass (SSet.opObjEquiv.symm e.edge) =
      originalEdgeClass ((pointedKanComparison.{u}).app (op ⦋1⦌) (simplicialNerveEdge (ordinaryStrictArrow a b g hg)).edge))
    (n : ℕ) (c : originalPointedObject (Y := sourceSphere n) (sourceSphereVertex n) ⟶
      originalPointedObject (Y := A) a) :
    originalPointedSphereHomEquiv n b (c ≫ homMk e) =
      let : A.obj.KanComplex := A.property
      let : B.obj.KanComplex := B.property
      map g.hom b hg (originalPointedSphereHomEquiv n a c) := by
  let : A.obj.KanComplex := A.property
  let : B.obj.KanComplex := B.property
  let s := sourceSphereVertex.{u} n
  let E := originalStrictPointedHomEquiv (A := sourceSphere n) s a
  let G := originalStrictPointedHomEquiv (A := sourceSphere n) s b
  let u := E.symm c
  let v := strictBasedHom a b g hg
  have hu : E u = c := E.apply_symm_apply c
  have hv := originalStrictPointedHomEquiv_edge a b e g hg h
  have hc : G (v ≫ u) = c ≫ homMk e :=
    (originalStrictPointedHomEquiv_comp s a b u v).trans (congrArg₂ (· ≫ ·) hu hv)
  have hY : originalPointedSphereHomEquiv n a c = originalStrictSphereGroupValue n a u :=
    (congrArg (originalPointedSphereHomEquiv n a) hu.symm).trans
      (originalPointedSphereHomEquiv_strict n a u)
  have hZ : originalPointedSphereHomEquiv n b (c ≫ homMk e) =
      originalStrictSphereGroupValue n b (v ≫ u) :=
    (congrArg (originalPointedSphereHomEquiv n b) hc.symm).trans
      (originalPointedSphereHomEquiv_strict n b (v ≫ u))
  exact hZ.trans ((originalStrictSphereGroupMap n a b g hg u).trans
    (congrArg (map (n := n + 1) (x := a) g.hom b hg) hY.symm))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
