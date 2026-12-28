module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.Classifier
public import HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge

import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalFixedBandMappingWithMarks
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift

/-! # HTT Lemma 7.2.2.25 for the canonical relative band classifier -/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeArrowInvariance HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.BandedGerbeLemma HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option autoImplicit false in
set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The marked mapping space for the canonical relative band classifier is equivalent to the
mapping space out of the source base. The chosen marked vertices lie over the prescribed
relative gerbes, and the ambient comparison selects exactly the identity-band summand. -/
theorem exists_relativeBandMappingSpaceComparison
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {t_X : X _⦋0⦌}
    (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (f₀ g₀ : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    letI := sliceHomotopyCart hX S
    letI := sliceHomotopyCart hX Y
    ∀ [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
      [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu : unbandedGerbeSliceVertex f₀ = SSet.yonedaEquiv (targetPoint ≫ α))
    (_hf : (unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f₀ = SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (piK_S :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      SphereHomotopyGroupData πS.sourceTopos (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    (Pα : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge))
    (iso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
        HomotopyCategory.mk A_S.val)
    (hiso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) :
          (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := piK_S.cartSlice
      letI := piK_S.grpObj
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
        preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos
          (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S) Pα
      letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
      IsMonHom iso_α.hom)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) (m + 1)
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂),
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    have hu_α : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ α)) :=
      hu ▸ isGerbe_unbandedGerbeSliceVertex hX f₀
    let ht_α : IsFinal (sliceAt X S)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1)
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos (m + 1) ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
    let χ := relativeBandFunctor hX m
    let c₀ := finalBandObject hX ht_X A_comm
    ∃ (f_A g_A : (bandedGerbesPullback (m + 2) χ (Over.forget c₀)) _⦋0⦌)
      (hf_A : (bandedGerbesIncl (m + 2) χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
        SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
      (hg_A : (bandedGerbesIncl (m + 2) χ (Over.forget c₀)).app (op ⦋0⦌) g_A =
        (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice),
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let q_arr : arrowMappingAmbient α g ⟶
        leftMappingSpace
          ((bandedGerbesIncl (m + 2) χ (Over.forget (finalBandObject hX ht_X A_comm))).app (op ⦋0⦌) f_A)
          ((bandedGerbesIncl (m + 2) χ (Over.forget (finalBandObject hX ht_X A_comm))).app (op ⦋0⦌) g_A) :=
      arrowMappingAmbientToLeftMapping α g ≫
        (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let P_banded : π₀ (arrowMappingAmbient α g) → Prop :=
      fun c ↦ isBandedPullbackSquareComponent (m + 2) χ (Over.forget (finalBandObject hX ht_X A_comm))
        f_A g_A (mapπ₀ q_arr c)
    (∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c) ∧
    HasSimplicialHomotopyInverse
      (bandedGerbesMappingSummandComparison hX (m + 2) χ (Over.forget (finalBandObject hX ht_X A_comm))
        f_A g_A q_arr) ∧
    HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g) ∧
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e := by
  intro S Y g_slice _ _ πS adjS A A_comm U_A_iso qS hqS hlimS πS₁ πS₂ hS₁ hS₂ qY hqY hlimY πY₁ πY₂ hY₁ hY₂
    A_S hAS A_Y hAY α hα₀ hu hf qKS hqKS hlimKS πKS₁ πKS₂ hKS₁ hKS₂ piK_S Pα iso_α hiso_α qgY hqgY hlimgY
    πgY₁ πgY₂ hgY₁ hgY₂ bandg hu_α ht_α bandK_S χ c₀
  obtain ⟨μ, ν, _, _, h⟩ := exists_canonicalFixedBandMappingSpaceComparison hX m ht_X f₀ g₀ πS adjS A A_comm U_A_iso
    hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf hqKS hlimKS hKS₁ hKS₂
    piK_S Pα iso_α hiso_α hqgY hlimgY hgY₁ hgY₂ bandg
  let f_A := classifierVertexOfMark hX m f₀ μ
  let g_A := classifierVertexOfMark hX m g₀ ν
  let hf_A := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
    (classifierVertexOfMark_fst hX m f₀ μ)).trans hf
  let hg_A := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
    (classifierVertexOfMark_fst hX m g₀ ν)).trans (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm
  exact ⟨f_A, g_A, hf_A, hg_A, h⟩

end HigherToposTheory.RelativeBandFunctor
