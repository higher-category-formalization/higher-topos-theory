module

import HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparisonSupport

/-! # Source maps of relative band morphisms

A coherent band square into a band over a final object is determined by its source map.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

private def bandArrowSource (X : SSet.{u + 1}) [X.Quasicategory] : discreteArrowCart X ⟶ X :=
  discreteArrowCartIncl X ≫ arrowEndpoint X 0

private noncomputable def bandToSource {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) : RelativeBand hX ⥤ X.HomotopyCategory :=
  relativeBandToDiscreteArrows hX ⋙ SSet.mapHomotopyCategory (bandArrowSource X)

private theorem bandArrowSource_app {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} (a : RelativeBand hX) :
    (bandArrowSource X).app (op ⦋0⦌) a.arrowVertex =
      (simplicialOvercategoryProjection (SSet.const a.base)).app (op ⦋0⦌) a.sliceVertex := by
  change (arrowEndpoint X 0).app (op ⦋0⦌)
    ((discreteArrowCartIncl X).app (op ⦋0⦌) a.arrowVertex) = _
  rw [a.discreteArrowCartIncl_arrowVertex]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (overcategoryArrow_source (SSet.const a.base)) (op ⦋0⦌)) a.sliceVertex

private theorem bandToSource_obj {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} (a : RelativeBand hX) :
    (bandToSource hX).obj a =
      HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const a.base)).app (op ⦋0⦌) a.sliceVertex) :=
  congrArg HomotopyCategory.mk (bandArrowSource_app a)

private theorem bandToSource_map_injective_of_final {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {a b : RelativeBand hX} (hb : IsFinal X b.base) :
    Function.Injective (fun f : a ⟶ b ↦ (bandToSource hX).map f) := by
  let : (discreteArrowCart X).Quasicategory := quasicategory_discreteArrowCart hX
  intro f g h
  apply RelativeBand.Hom.ext
  obtain ⟨s, hs⟩ := exists_edge_of_homotopyCategory_hom f.hom
  obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom g.hom
  rw [← hs, ← ht]
  apply homMk_eq_of_map_discreteArrowCartIncl_eq hX
  apply arrowHom_ext_of_isFinal
  · change IsFinal X ((discreteArrowCartTarget X).app (op ⦋0⦌) b.arrowVertex)
    rwa [b.discreteArrowCartTarget_arrowVertex]
  · change homotopyCategoryMap (arrowEndpoint X 0) (homMk (s.map (discreteArrowCartIncl X))) =
      homotopyCategoryMap (arrowEndpoint X 0) (homMk (t.map (discreteArrowCartIncl X)))
    rw [← homotopyCategoryMap_homMk, ← homotopyCategoryMap_homMk,
      homotopyCategoryMap_comp_law, homotopyCategoryMap_comp_law, hs, ht]
    exact h

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem bandToSource_map_eq_sliceMapOfEdge {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {a b : RelativeBand hX} (f : a ⟶ b)
    (s : Edge a.arrowVertex b.arrowVertex) (hs : homMk s = f.hom)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base)
      (SSet.yonedaEquiv.symm ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge)) :
    eqToHom (bandToSource_obj a).symm ≫ (bandToSource hX).map f ≫ eqToHom (bandToSource_obj b) =
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const a.base))
        (sliceMapOfEdge s P) ≫ homMk (P.edge b.sliceVertex) := by
  let e := (s.map (discreteArrowCartTarget X)).ofEq
    a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
  let F := ArrowsOver.ofSource e
  let G := ArrowsOver.ofTarget e
  let H := ArrowsOver.source e
  let w := liftEdgeToArrowsOver s
  let wₛ := w.map H
  let w₀ := s.map (bandArrowSource X)
  have he : wₛ.edge = w₀.edge := by
    change (arrowEndpoint X 0).app (op ⦋1⦌)
      ((ArrowsOver.toArrow e).app (op ⦋1⦌) w.edge) =
      (arrowEndpoint X 0).app (op ⦋1⦌) ((discreteArrowCartIncl X).app (op ⦋1⦌) s.edge)
    exact congrArg ((arrowEndpoint X 0).app (op ⦋1⦌)) (liftEdgeToArrowsOver_map_toArrow s)
  let hF := ArrowsOver.ofSource_source e
  let hG := ArrowsOver.ofTarget_source e
  let ha := ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) a.sliceVertex
  let hb := ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) b.sliceVertex
  let hp := ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌))
    (P.functor.app (op ⦋0⦌) b.sliceVertex)
  have hm : homMk wₛ =
      eqToHom (congrArg HomotopyCategory.mk (ha.trans (bandArrowSource_app a).symm)) ≫
        homMk w₀ ≫ eqToHom (congrArg HomotopyCategory.mk ((bandArrowSource_app b).trans hb.symm)) :=
    homMk_eq_of_edge_eq_with_casts wₛ w₀ he
  have hP : homMk ((P.overEdge b.sliceVertex).map H) =
      eqToHom (congrArg HomotopyCategory.mk hp) ≫
        homMk (P.edge b.sliceVertex) ≫ eqToHom (congrArg HomotopyCategory.mk hb.symm) :=
    homMk_eq_of_edge_eq_with_casts _ _ (P.overEdge_map_source b.sliceVertex)
  have h := congrArg (homotopyCategoryMap H) (P.factorOverEdge_spec (homMk w))
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk] at h
  change homotopyCategoryMap H (homotopyCategoryMap F (sliceMapOfEdge s P)) ≫ _ = homMk wₛ at h
  rw [hP, hm, ← homotopyCategoryMap_homMk, hs] at h
  have hpre := congrArg (fun k ↦ eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
    k ≫ eqToHom (congrArg HomotopyCategory.mk hb)) h
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id] at hpre
  have hSlice := homotopyCategoryMap_comp_eq_law (F := F) (G := H) hF (sliceMapOfEdge s P)
  have hLhs : eqToHom (bandToSource_obj a).symm ≫ (bandToSource hX).map f ≫
      eqToHom (bandToSource_obj b) =
      eqToHom (congrArg HomotopyCategory.mk (bandArrowSource_app a).symm) ≫
        homotopyCategoryMap (bandArrowSource X) f.hom ≫
          eqToHom (congrArg HomotopyCategory.mk (bandArrowSource_app b)) := rfl
  refine hLhs.trans (hpre.symm.trans ?_)
  calc
    _ = (eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
        homotopyCategoryMap H (homotopyCategoryMap F (sliceMapOfEdge s P)) ≫
          eqToHom (congrArg HomotopyCategory.mk hp)) ≫ homMk (P.edge b.sliceVertex) := by
      simp only [Category.assoc]
    _ = _ := congrArg (· ≫ homMk (P.edge b.sliceVertex)) hSlice

end HigherToposTheory.RelativeBandFunctor
