module

import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedArrowCones
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedArrowEdges
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparisonSupport
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ProjectedCotensorTriangle

/-! # A sphere cone on the cartesian pullback face -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rightConeOverEdgeOfCone_pullback_face
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge))
    {g : (sliceAt X Y) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const g) (hlim : IsLimitDiagram q)
    {a : (sliceAt X Y) _⦋0⦌} (ha : limitConeApex q = a)
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hFace : sArr = IntervalCorrespondence.intervalEdge g ≫ P.square)
    (ht : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = arrowEdgeRightDiagram m sArr)
    (hlimR : IsLimitDiagram R)
    (hlimR₀ : IsLimitDiagram (R ≫ arrowEndpoint X 0))
    (hlimR₁ : IsLimitDiagram (R ≫ arrowEndpoint X 1))
    (hd₀ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (sphereRightConeVertex m) = S)
    (hd₁ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (sphereRightConeVertex m) = Y)
    (he₀ : arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const (P.functor.app (op ⦋0⦌) g)))
    (he₁ : arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const Y) (SSet.const g)) :
    have hqP : simplicialJoinInr _ _ ≫ (q ≫ P.functor) =
        SSet.const (P.functor.app (op ⦋0⦌) g) := by
      rw [← Category.assoc, hq, SSet.const_comp]
    have haP : limitConeApex (q ≫ P.functor) = P.functor.app (op ⦋0⦌) a := by
      dsimp only [limitConeApex]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact congrArg (P.functor.app (op ⦋0⦌) ·) ha
    have hr₀ : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) =
        arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by rw [← Category.assoc, hR]
    have hr₁ : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) =
        arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 := by rw [← Category.assoc, hR]
    let i₀ := rightConeComparisonFromSlice hqP (P.isLimitDiagram_comp_functor hlim)
      hd₀ he₀ hr₀ hlimR₀ haP
    let i₁ := rightConeComparisonFromSlice hq hlim hd₁ he₁ hr₁ hlimR₁ ha
    homMk (P.overEdge a) ≫ homotopyCategoryMap (ArrowsOver.ofTarget e) i₁.hom =
      homotopyCategoryMap (ArrowsOver.ofSource e) i₀.hom ≫
        homMk (rightConeOverEdgeOfCone ht hR hd₀ hd₁) := by
  intro hqP haP hr₀ hr₁ i₀ i₁
  have hApp := rightConeOverEdge_of_fixedArrowCone ht hd₀ hd₁ hR hlimR hlimR₀ hlimR₁
    hqP (P.isLimitDiagram_comp_functor hlim) hq hlim he₀ he₁ (q ≫ slicePullbackToFixedArrow P)
    (v_s := (slicePullbackToFixedArrow P).app (op ⦋0⦌) g)
    (by rw [← Category.assoc, hq, SSet.const_comp])
    (by rw [hFace]; exact slicePullbackToFixedArrow_vertex P g)
    (by rw [Category.assoc, slicePullbackToFixedArrow_endpoint_zero, Category.assoc])
    (by rw [Category.assoc, slicePullbackToFixedArrow_endpoint_one])
  have hEdge : (fixedArrowEdge e (limitConeApex (q ≫ slicePullbackToFixedArrow P))).edge =
      (P.overEdge a).edge := by
    have hApexP : limitConeApex (q ≫ slicePullbackToFixedArrow P) =
        (slicePullbackToFixedArrow P).app (op ⦋0⦌) a := by
      dsimp only [limitConeApex]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact congrArg ((slicePullbackToFixedArrow P).app (op ⦋0⦌) ·) ha
    rw [hApexP]
    exact fixedArrowEdge_slicePullbackToFixedArrow P a
  have hMapEq {C D : SSet.{u + 1}} (F : C ⟶ D) {v w : C _⦋0⦌}
      (h : HomotopyCategory.mk v = HomotopyCategory.mk w) :
      homotopyCategoryMap F (eqToHom h) =
        eqToHom (congrArg (SSet.mapHomotopyCategory F).obj h) :=
    eqToHom_map (SSet.mapHomotopyCategory F) h
  dsimp only at hApp
  rw [homMk_ofEq_aux, homMk_eq_of_edge_eq_with_casts _ (P.overEdge a) hEdge] at hApp
  have hh := congrArg (castVertex (ArrowsOver.ofSource e) haP.symm ≫ ·) hApp
  simpa only [castVertex, i₀, i₁, rightConeComparisonFromSlice, Iso.trans_hom,
    eqToIso.hom, hMapEq, homotopyCategoryMap_comp, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using hh

end HigherToposTheory.RelativeBandFunctor
