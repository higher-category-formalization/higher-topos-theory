module

import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedArrowCones
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedArrowEdges
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparisonSupport

/-! # A sphere cone on the face lying in one slice -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rightConeOverEdgeOfCone_slice_face
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    {f g : (sliceAt X S) _⦋0⦌} (l : Edge f g)
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S)}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge l))
    (hQ₀ : IsLimitDiagram (Q ≫ arrowEndpoint _ 0))
    (hQ₁ : IsLimitDiagram (Q ≫ arrowEndpoint _ 1))
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hFace : sArr = SSet.yonedaEquiv.symm l.edge ≫ overcategoryArrow (SSet.const S))
    (ht : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm (Edge.id S).edge)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = arrowEdgeRightDiagram m sArr)
    (hlimR : IsLimitDiagram R)
    (hlimR₀ : IsLimitDiagram (R ≫ arrowEndpoint X 0))
    (hlimR₁ : IsLimitDiagram (R ≫ arrowEndpoint X 1))
    (hd₀ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (sphereRightConeVertex m) = S)
    (hd₁ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (sphereRightConeVertex m) = S)
    (he₀ : arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const f))
    (he₁ : arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const g))
    (J : ArrowsOver (Edge.id S) ⟶ ArrowsOver e)
    (hJArrow : J ≫ ArrowsOver.toArrow e = ArrowsOver.toArrow (Edge.id S))
    (hJInterval : J ≫ ArrowsOver.toInterval e = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (hSrc : ArrowsOver.ofSource (Edge.id S) ≫ J = ArrowsOver.ofSource e)
    (hTgt : ArrowsOver.ofTarget (Edge.id S) ≫ J = ArrowsOver.ofSource e) :
    have hr₀ : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) =
        arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by rw [← Category.assoc, hR]
    have hr₁ : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) =
        arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 := by rw [← Category.assoc, hR]
    let j₀ := rightConeComparisonFromSlice (sphereCotensorArrowCone_base_zero hQ) hQ₀
      hd₀ he₀ hr₀ hlimR₀ rfl
    let j₁ := rightConeComparisonFromSlice (sphereCotensorArrowCone_base_one hQ) hQ₁
      hd₁ he₁ hr₁ hlimR₁ rfl
    let k := eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hSrc (op ⦋0⦌)) (rightConeSliceVertex hd₀ hr₀)).symm) ≫
      homotopyCategoryMap J (homMk (rightConeOverEdgeOfCone ht hR hd₀ hd₁)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hTgt (op ⦋0⦌)) (rightConeSliceVertex hd₁ hr₁)))
    homotopyCategoryMap (ArrowsOver.ofSource e) (homMk (sphereCotensorApexEdge Q)) ≫
        homotopyCategoryMap (ArrowsOver.ofSource e) j₁.hom =
      homotopyCategoryMap (ArrowsOver.ofSource e) j₀.hom ≫ k := by
  intro hr₀ hr₁ j₀ j₁ k
  have hApp := rightConeOverEdge_of_fixedArrowCone ht hd₀ hd₁ hR hlimR hlimR₀ hlimR₁
    (sphereCotensorArrowCone_base_zero hQ) hQ₀
    (sphereCotensorArrowCone_base_one hQ) hQ₁ he₀ he₁ (Q ≫ arrowOfSliceToFixedId S)
    (v_s := (arrowOfSliceToFixedId S).app (op ⦋0⦌)
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge l))
    (by rw [← Category.assoc, hQ, SSet.const_comp])
    (by rw [hFace]; exact arrowOfSliceToFixedId_vertex l)
    (by rw [Category.assoc, arrowOfSliceToFixedId_endpoint, Category.assoc])
    (by rw [Category.assoc, arrowOfSliceToFixedId_endpoint, Category.assoc])
  have hEdge := fixedArrowEdge_id_apex_map J hJArrow hJInterval Q
  let F := ArrowsOver.ofSource e
  have hPush := congrArg (homotopyCategoryMap J) hApp
  dsimp only at hPush
  simp only [homotopyCategoryMap_comp, homotopyCategoryMap_homMk] at hPush
  simp only [homotopyCategoryMap_comp_cast hSrc, homotopyCategoryMap_comp_cast hTgt] at hPush
  rw [homMk_map_ofEq_eq_of_edge_eq J
    (fixedArrowEdge (Edge.id S) (limitConeApex (Q ≫ arrowOfSliceToFixedId S)))
    ((sphereCotensorApexEdge Q).map F) hEdge] at hPush
  have hh := congrArg (fun u ↦ eqToHom (congrArg HomotopyCategory.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app hSrc (op ⦋0⦌))
      (limitConeApex (Q ≫ arrowEndpoint _ 0))).symm) ≫ u ≫
    eqToHom (congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app hTgt (op ⦋0⦌))
        (rightConeSliceVertex hd₁ hr₁)))) hPush
  have hMapEq {C D : SSet.{u + 1}} (P : C ⟶ D) {v w : C _⦋0⦌}
      (h : HomotopyCategory.mk v = HomotopyCategory.mk w) :
      homotopyCategoryMap P (eqToHom h) =
        eqToHom (congrArg (SSet.mapHomotopyCategory P).obj h) :=
    eqToHom_map (SSet.mapHomotopyCategory P) h
  simpa only [j₀, j₁, rightConeComparisonFromSlice, Iso.trans_hom, eqToIso.hom, k,
    hMapEq, homotopyCategoryMap_comp, homotopyCategoryMap_homMk, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using hh

end HigherToposTheory.RelativeBandFunctor
