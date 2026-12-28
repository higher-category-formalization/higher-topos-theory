module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedStrictHomEquiv
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedEdgeStrictification
import all HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest

/-! Read the exact equality of pointed class arrows in the endpoint
coordinates of the original pointed Hom comparison. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

private theorem originalArrow_eq_transport {C : Type*} [Category C] {f g : Arrow C} (h : f = g) :
    eqToHom (congrArg Arrow.left h).symm ≫ f.hom ≫ eqToHom (congrArg Arrow.right h) = g.hom := by
  subst g
  simp

private theorem originalPointedMap_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {x y : C} (h : x = y) : F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst y
  exact F.map_id x

private theorem originalPointedStrictClass_toOp {A B : KanCat.{u}}
    (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b)))
    (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b)
    (h : originalEdgeClass (SSet.opObjEquiv.symm e.edge) =
      originalEdgeClass ((pointedKanComparison.{u}).app (op ⦋1⦌) (simplicialNerveEdge (C := D.{u}) (ordinaryStrictArrow a b g hg)).edge)) :
    Arrow.mk (homMk e).op =
      Arrow.mk (originalStrictPointedToOp.{u}.map (homMk (simplicialNerveEdge (C := D.{u}) (ordinaryStrictArrow a b g hg)))) := by
  let C := (opHomotopyEquiv pointedNerve.{u}).functor
  let e' := edgeToOpFlip e
  let d := (simplicialNerveEdge (C := D.{u}) (ordinaryStrictArrow a b g hg)).map pointedKanComparison.{u}
  have he : originalEdgeClass (SSet.opObjEquiv.symm e.edge) = Arrow.mk (homMk e') :=
    originalEdgeClass_edge e'
  have hd : originalEdgeClass ((pointedKanComparison.{u}).app (op ⦋1⦌)
      (simplicialNerveEdge (C := D.{u}) (ordinaryStrictArrow a b g hg)).edge) = Arrow.mk (homMk d) :=
    originalEdgeClass_edge d
  have hc := congrArg (fun t : Arrow ((pointedNerve.{u}).op).HomotopyCategory => Arrow.mk (C.map t.hom))
    (he.symm.trans (h.trans hd))
  have hOp : C.map (homMk e') = (homMk e).op := by
    have hh := opHomotopyToOp_map_homMk e'
    have he' : edgeOpFlip e' = e := Edge.ext (Equiv.apply_symm_apply SSet.opObjEquiv _)
    exact hh.trans (congrArg (fun t => (homMk t).op) he')
  exact (congrArg Arrow.mk hOp).symm.trans hc

/-- A strictification on the exact pointed source and target determines
the same ordinary Hom as the original pointed edge. -/
theorem originalStrictPointedHomEquiv_edge {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b)))
    (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b)
    (h : originalEdgeClass (SSet.opObjEquiv.symm e.edge) =
      originalEdgeClass ((pointedKanComparison.{u}).app (op ⦋1⦌) (simplicialNerveEdge (C := D.{u}) (ordinaryStrictArrow a b g hg)).edge)) :
    originalStrictPointedHomEquiv a b (strictBasedHom a b g hg) = homMk e := by
  let E := originalStrictPointedToOp.{u}
  let d := simplicialNerveEdge (C := D.{u}) (ordinaryStrictArrow a b g hg)
  let ha := congrArg (HomotopyCategory.mk (X := SimplicialNerve D.{u})) (ordinaryStrictVertex_eq a)
  let hb := congrArg (HomotopyCategory.mk (X := SimplicialNerve D.{u})) (ordinaryStrictVertex_eq b)
  let K := homMk d
  have hA := originalPointedStrictClass_toOp a b e g hg h
  have hArrow := originalArrow_eq_transport hA.symm
  apply Quiver.Hom.op_inj
  rw [originalStrictPointedHomEquiv_readback]
  have hK : E.map (strictBasedHom a b g hg) =
      eqToHom (congrArg E.obj hb).symm ≫ E.map K ≫ eqToHom (congrArg E.obj ha) := by
    change E.map (eqToHom hb.symm ≫ K ≫ eqToHom ha) = _
    rw [Functor.map_comp, Functor.map_comp, originalPointedMap_eqToHom, originalPointedMap_eqToHom]
  rw [hK]
  change _ = (homMk e).op
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact hArrow

end
end HigherToposTheory.HoyoisEquivalenceRecognition
