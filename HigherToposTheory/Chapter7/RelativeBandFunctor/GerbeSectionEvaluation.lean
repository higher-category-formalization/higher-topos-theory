module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.CircleGerbeSplitting
public import HigherToposTheory.Chapter7.RelativeBandFunctor.LocalGerbeSplitting
public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeSource
public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
public import HigherToposTheory.Chapter7.BandedGerbeLemma72225

import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeSource
import all HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalMarkFromBanding
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficient
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalFixedBandMappingComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeProductBanding
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialSourceFinality
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CircleGerbeSplitting
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CircleGerbeClassifier
import all HigherToposTheory.Chapter7.RelativeBandFunctor.LocalGerbeSplitting

/-! # Evaluation on a trivial banded gerbe (HTT Lemma 7.2.2.25)

Choose one section of the product projection before varying the target. The
comparison uses the identity-band summand of the ambient arrow mapping space.
Degree one uses the full subcategory of geometric circle markings.
-/

open HigherToposTheory.BandedGerbeFixedBandBridge
open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeArrowInvariance HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeBandFunctor

open SSet.HomotopyCategory (homMk)

/-- The arrow diagram of a section in the slice. -/
public noncomputable abbrev sectionShape {X : SSet.{u + 1}} {a b : X _⦋0⦌} (e : Edge a b) :
    ArrowShape.{u + 1} ⟶ X :=
  arrowShapeIso.hom ≫ SSet.yonedaEquiv.symm e.edge

/-- The section diagram starts at the identity of the base. -/
public theorem sectionShape_source {X : SSet.{u + 1}} {a b : X _⦋0⦌} (e : Edge a b) :
    UndercategoryMappingFiber.sourcePoint ≫ sectionShape e = SSet.const a :=
  sourcePoint_shapeOfEdge e

set_option backward.isDefEq.respectTransparency false in
theorem suppliedProductSection
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : CommGrp (discreteObjectsCategory X)) (m : ℕ)
    (f : (unbandedGerbes X (m + 1) : SSet.{u + 1}) _⦋0⦌) :
    let S := (unbandedGerbesTarget X (m + 1)).app (op ⦋0⦌) f
    let K := abelianEMTarget hX (m + 1) A
    ∀ {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (_hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const S) (SSet.const K))
    (_hlim : IsLimitDiagram q)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) K}
    (_h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (_h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q),
    unbandedGerbeSliceVertex f = overcategoryVertex p₁ →
    Nonempty (Edge (overcategoryVertex (Edge.id S)) (unbandedGerbeSliceVertex f)) := by
  intro S K q hq hlim p₁ p₂ h₁ h₂ hf
  obtain ⟨πS, adjS, -⟩ := hX.exists_geometricMorphism_slice S
  let p := abelianEMObject hX (m + 1) A
  have hK : IsGerbe (m + 1) K :=
    (isEilenbergMacLaneObject_iff.1 (isEilenbergMacLaneObject_abelianEMObject hX _ A)).2
  obtain ⟨s, _, _, _, _, _, _⟩ := exists_trivialGerbeProductSource hX
    (arrowVertexEdge p.val) (pointFinal p) hK πS adjS hq hlim h₁ h₂
  rw [hf]
  exact ⟨s⟩

/-- The fixed-band projection is the faithful forgetful functor of an overcategory. -/
public theorem faithful_fixedBandForget
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    (fixedBandForget hX ht A).Faithful := by
  change (Over.forget (finalBandObject hX ht A)).Faithful
  infer_instance

/-- The comparison from the fixed-band summand commutes up to homotopy
with evaluation at the specified section. -/
@[expose] public def IsSectionEvaluation
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {B : Type (u + 1)} [Category.{u + 1} B] {c₀ : B}
    {φ : Over c₀ ⥤ B} [hφ : φ.Faithful]
    {χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B}
    {S : X _⦋0⦌} (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (g : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌)
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌)
    (e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g)) : Prop :=
    ∃ (hf_A : (bandedGerbesIncl n χ φ).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl n χ φ).app (op ⦋0⦌) g_A = g),
    let q_arr := arrowMappingAmbientToLeftMapping α g ≫
      (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let P := fun c : π₀ (arrowMappingAmbient α g) ↦
      isBandedPullbackSquareComponent n χ φ f_A g_A (mapπ₀ q_arr c)
    let comparison := bandedGerbesMappingSummandComparison hX n χ φ f_A g_A q_arr
    let evaluation := (LeanFormalizations.Quasicategories.componentSubcomplex P).ι ≫
      arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g
    HasSimplicialHomotopyInverse comparison ∧ HasSimplicialHomotopyInverse evaluation ∧
      Nonempty (SSet.Homotopy (comparison ≫ e) evaluation)

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- HTT 7.2.2.25 at the two specified circle marks. -/
theorem homotopyEquiv_of_pointedCircleBanding
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (f₀ g₀ : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f₀
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    ∀ [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
      [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
      [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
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
    (_hf : (unbandedGerbesIncl X 1).app (op ⦋0⦌) f₀ = SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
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
    (D : letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      PointedSphereFibre πS.sourceTopos 0 (edgeOfArrowShape α)
      (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S)
      (grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)))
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
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂),
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    have hu_α : IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ α)) :=
      hu ▸ isGerbe_unbandedGerbeSliceVertex hX f₀
    let ht_α : IsFinal (sliceAt X S)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos 0 ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) D.sphere D.pullback D.iso D.isMonHom)
    have hqK' : simplicialJoinInr _ _ ≫ qKS =
        coprod.desc (SSet.const (unbandedGerbeSliceVertex f₀)) (SSet.const A_S.val) := by
      rw [hu]; exact hqKS
    letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    let bK := bandK_S.castBase hu.symm hqK'
    let p₀ := eqToHom (congrArg HomotopyCategory.mk (congrArg
      ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) hAS)) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πS₁)) ≫
          HomotopyCategory.homMk πS₂
    let p₁ := eqToHom (congrArg HomotopyCategory.mk (congrArg
      ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫
          HomotopyCategory.homMk πY₂
    let μ := circleMarkOfBanding hX f₀ A_S hqK' hlimKS (p₁ := πKS₁.ofEq rfl hu.symm)
      (by exact hKS₁) hKS₂ bK p₀
    let ν := circleMarkOfBanding hX g₀ A_Y hqgY hlimgY hgY₁ hgY₂ bandg p₁
    let χ := relativeCircleMarkingClassifier hX
    let c₀ := HomotopyCategory.mk A.val
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    ∀ (f_A g_A : (relativeCircleMarks hX c₀) _⦋0⦌)
      (hf₀ : (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A = f₀)
      (hg₀ : (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A = g₀),
    eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) v)) hf₀.symm) ≫
      relativeCircleMarkOfVertex hX c₀ f_A = μ →
    eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) v)) hg₀.symm) ≫
      relativeCircleMarkOfVertex hX c₀ g_A = ν →
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e ∧ IsSectionEvaluation hX (φ := Over.forget c₀) α hα₀ g f_A g_A e := by
  intro S Y g_slice _ _ _ _ πS adjS A A_comm U_A_iso qS hqS hlimS πS₁ πS₂ hS₁ hS₂
    qY hqY hlimY πY₁ πY₂ hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf qKS hqKS hlimKS πKS₁ πKS₂
    hKS₁ hKS₂ D qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg hu_α ht_α bandK_S hqK' bK
    p₀ p₁ μ ν χ c₀ g f_A g_A hf₀ hg₀ hμ hν
  obtain ⟨_, hc, heval, _⟩ := canonicalCircleFixedBandMappingSpaceComparison hX f₀ g₀ πS adjS
    A A_comm U_A_iso hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf
    hqKS hlimKS hKS₁ hKS₂ D.sphere D.pullback D.iso D.isMonHom hqgY hlimgY hgY₁ hgY₂ bandg
  let fMark := relativeCircleVertexOfApexMark hX f₀ μ
  let gMark := relativeCircleVertexOfApexMark hX g₀ ν
  have hf₁ := bandedGerbeVertexOfMark_fst χ f₀ (eqToHom (relativeCircleMarkingClassifier_obj hX f₀) ≫ μ)
  have hg₁ := bandedGerbeVertexOfMark_fst χ g₀ (eqToHom (relativeCircleMarkingClassifier_obj hX g₀) ≫ ν)
  have hfMark := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·) hf₁).trans hf
  have hgMark := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·) hg₁).trans
    (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm
  obtain ⟨e, he, hcomm⟩ :=
    homotopyEquiv_of_gerbeSectionComparison hX α hα₀ g fMark gMark hfMark hgMark hc heval
  have hf' : fMark = f_A :=
    markedVertex_ext (hf₁.trans hf₀.symm)
      ((bandedGerbeVertexOfMark_snd _ _ _).trans (circleMark_snd hX hf₀ hμ).symm)
  have hg' : gMark = g_A :=
    markedVertex_ext (hg₁.trans hg₀.symm)
      ((bandedGerbeVertexOfMark_snd _ _ _).trans (circleMark_snd hX hg₀ hν).symm)
  rw [← hf', ← hg']
  exact ⟨e, he, hfMark, hgMark, hc, heval, hcomm⟩

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation for the supplied section and the original geometric marks. -/
theorem homotopyEquiv_of_circleGerbeSection
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : CommGrp (discreteObjectsCategory X))
    (v w : (circleBandedGerbes hX A : SSet.{u + 1}) _⦋0⦌) :
    let c := HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val
    let p := pullback.fst (relativeCircleMarkingClassifier hX) (nerveMap (Over.forget c))
    let f := p.app (op ⦋0⦌) v.val
    let g := p.app (op ⦋0⦌) w.val
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
    let a := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) (unbandedGerbeSliceVertex g)
    ∀ s : Edge (overcategoryVertex (Edge.id S)) (unbandedGerbeSliceVertex f),
    ∃ e : leftMappingSpace v.val w.val ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) a),
      HasSimplicialHomotopyInverse e ∧
        IsSectionEvaluation hX (φ := Over.forget c) (sectionShape s) (sectionShape_source s) a v.val w.val e := by
  intro c p f g S Y a s
  let B := HomotopyCategory.objEquiv A.X
  let := grpObjOfDiscreteIso hX B A.toGrp (Iso.refl _)
  let P := fun z : (relativeCircleMarks hX c).HomotopyCategory ↦
    IsCircleBanding hX B (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv z))
      (relativeCircleMarkOfVertex hX c (HomotopyCategory.objEquiv z))
  have hv : IsCircleBanding hX B f (relativeCircleMarkOfVertex hX c v.val) :=
    (mem_fullSubcategory_obj_zero P v.val).1 v.property
  have hw : IsCircleBanding hX B g (relativeCircleMarkOfVertex hX c w.val) :=
    (mem_fullSubcategory_obj_zero P w.val).1 w.property
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX S
  let := sliceHomotopyCart hX Y
  let := discSliceCart hX S
  let := discSliceBraided hX S
  obtain ⟨π, adj, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlS, pS, rS, hpS, hrS, AS, hAS,
    qf, hqf, hlf, pf, rf, hpf, hrf, bf, hμ⟩ := hv
  obtain ⟨qY, hqY, hlY, pY, rY, hpY, hrY, AY, hAY,
    qg, hqg, hlg, pg, rg, hpg, hrg, bg, hν⟩ := hw
  let α := sectionShape s
  have h₀ := sectionShape_source s
  have hu : unbandedGerbeSliceVertex f = SSet.yonedaEquiv (targetPoint ≫ α) := by
    rw [show targetPoint ≫ α = _ from targetPoint_shapeOfEdge s, SSet.yonedaEquiv_const]
  have hf : (unbandedGerbesIncl X 1).app (op ⦋0⦌) f =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) := by
    rw [sectionArrow, ← Category.assoc, show targetPoint ≫ α = _ from targetPoint_shapeOfEdge s,
      SSet.const_comp, overcategoryArrow_unbandedGerbeSliceVertex, SSet.yonedaEquiv_const]
  have ht : IsFinal (sliceAt X S) (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
    rw [show UndercategoryMappingFiber.sourcePoint ≫ α = _ from h₀, SSet.yonedaEquiv_const]
    exact isFinal_overcategoryVertex_id S
  have hq : simplicialJoinInr _ _ ≫ qf =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const AS.val) := by
    rw [← hu]; exact hqf
  obtain ⟨D, hD⟩ := exists_pointedFibre_of_banding π.sourceTopos ht
    (isGerbe_unbandedGerbeSliceVertex hX f) AS (commGrpInverseImage π A)
    (constantSliceDiscreteIso π adj B A (Iso.refl _) hqS hlS hpS hrS AS hAS) hqf hlf hpf hrf
    (grpObjOfDiscreteIso_constantSlice_eq hX π adj B A (Iso.refl _) hqS hlS hpS hrS AS hAS)
    bf hu (edgeOfArrowShape α)
  refine homotopyEquiv_of_pointedCircleBanding hX f g π adj B A
    (Iso.refl _) hqS hlS hpS hrS hqY hlY hpY hrY AS hAS AY hAY α h₀ hu hf
    hq hlf (πKS₁ := pf.ofEq rfl hu) (by exact hpf) hrf D hqg hlg hpg hrg bg
    v.val w.val rfl rfl ?_ ?_
  · rw [eqToHom_refl, Category.id_comp, hμ, hD]
  · rw [eqToHom_refl, Category.id_comp]
    exact hν

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the specified section in the full category of banded circle gerbes. -/
public theorem circleSectionEvaluation
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : CommGrp (discreteObjectsCategory X))
    (v w : (circleBandedGerbes hX A : SSet.{u + 1}) _⦋0⦌) :
    let c := HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val
    let p := pullback.fst (relativeCircleMarkingClassifier hX) (nerveMap (Over.forget c))
    let f := p.app (op ⦋0⦌) v.val
    let g := p.app (op ⦋0⦌) w.val
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
    let a := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) (unbandedGerbeSliceVertex g)
    ∀ s : Edge (overcategoryVertex (Edge.id S)) (unbandedGerbeSliceVertex f),
    letI := isIso_leftMappingSpaceMap_circleBandedGerbes hX A v w
    let i := asIso (leftMappingSpaceMap (circleBandedGerbes hX A).ι v w)
    ∃ E : leftMappingSpace v w ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) a),
      HasSimplicialHomotopyInverse E ∧
        IsSectionEvaluation hX (φ := Over.forget c) (sectionShape s) (sectionShape_source s) a v.val w.val (i.inv ≫ E) := by
  intro c p f g S Y a s i
  obtain ⟨e, he, hcomm⟩ := homotopyEquiv_of_circleGerbeSection hX A v w s
  let := (isRightFibration_circleBandedGerbesTarget hX A).innerFibration
  let := quasicategory_of_innerFibration (circleBandedGerbesTarget hX A)
  let : (leftMappingSpace v w).KanComplex := leftMappingSpace_kanComplex _ _
  let : (leftMappingSpace v.val w.val).KanComplex := isFibrant_of_fibration i.inv
  let : (leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) a)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  refine ⟨i.hom ≫ e, hasSimplicialHomotopyInverse_of_iso_square e (i.hom ≫ e)
    i.inv (𝟙 _) (by simp) he, ?_⟩
  rw [Iso.inv_hom_id_assoc]
  exact hcomm

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem markedEvaluation_of_pointedBanding
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {t_X : X _⦋0⦌}
    (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (f₀ g₀ : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    ∀ [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
      [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
      [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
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
    (D : letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      PointedSphereFibre πS.sourceTopos (m + 1) (edgeOfArrowShape α)
      (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S)
      (grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)))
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
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) D.sphere D.pullback D.iso D.isMonHom)
    have hqK' : simplicialJoinInr _ _ ≫ qKS =
        coprod.desc (SSet.const (unbandedGerbeSliceVertex f₀)) (SSet.const A_S.val) := by
      rw [hu]; exact hqKS
    letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    let bK := bandK_S.castBase hu.symm hqK'
    let D_f := gerbeBandDescentData hX m f₀
    let D_g := gerbeBandDescentData hX m g₀
    let c₀ := finalBandObject hX ht_X A_comm
    let β₀ := (D_f.markingOfBanding hqK' hlimKS (p₁ := πKS₁.ofEq rfl hu.symm)
      (by exact hKS₁) hKS₂ bK).hom ≫ eqToHom (congrArg HomotopyCategory.mk hAS)
    let β₁ := (D_g.markingOfBanding hqgY hlimgY hgY₁ hgY₂ bandg).hom ≫ eqToHom (congrArg HomotopyCategory.mk hAY)
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht_X A_comm
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    ∀ (f_A g_A : (bandedGerbes hX ht_X A_comm m) _⦋0⦌)
      (μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f₀) ⟶ c₀)
      (ν : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk g₀) ⟶ c₀),
    (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A = f₀ →
    ((pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) f_A).obj 0 =
      Over.mk (eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk f₀))
        (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ μ) →
    fixedBandMarkCoefficientMap hX ht_X A_comm U_A_iso μ =
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const S)) β₀ ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πS₁)) ≫
          HomotopyCategory.homMk πS₂ →
    (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) g_A = g₀ →
    ((pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) g_A).obj 0 =
      Over.mk (eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk g₀))
        (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ ν) →
    fixedBandMarkCoefficientMap hX ht_X A_comm U_A_iso ν =
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const Y)) β₁ ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫
          HomotopyCategory.homMk πY₂ →
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e ∧ IsSectionEvaluation hX (χ := χ) (c₀ := c₀) (φ := φ) (hφ := faithful_fixedBandForget hX ht_X A_comm) α hα₀ g f_A g_A e := by
  intro S Y g_slice _ _ _ _ πS adjS A A_comm U_A_iso qS hqS hlimS πS₁ πS₂ hS₁ hS₂
    qY hqY hlimY πY₁ πY₂ hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf qKS hqKS hlimKS πKS₁ πKS₂
    hKS₁ hKS₂ D qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg hu_α ht_α bandK_S hqK' bK
    D_f D_g c₀ β₀ β₁ χ φ g f_A g_A μ ν hf₁ hf₂ hμ hg₁ hg₂ hν
  obtain ⟨_, hc, heval, _⟩ := canonicalFixedBandMappingSpaceComparison hX m ht_X f₀ g₀ πS adjS
    A A_comm U_A_iso hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf
    hqKS hlimKS hKS₁ hKS₂ D.sphere D.pullback D.iso D.isMonHom hqgY hlimgY hgY₁ hgY₂ bandg μ ν hμ hν
  let fMark := classifierVertexOfMark hX m f₀ μ
  let gMark := classifierVertexOfMark hX m g₀ ν
  let hfMark := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
    (classifierVertexOfMark_fst hX m f₀ μ)).trans hf
  let hgMark := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
    (classifierVertexOfMark_fst hX m g₀ ν)).trans (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm
  have hf' : classifierVertexOfMark hX m f₀ μ = f_A :=
    markedVertex_ext ((classifierVertexOfMark_fst hX m f₀ μ).trans hf₁.symm)
      ((bandedGerbeVertexOfMark_snd _ _ _).trans hf₂.symm)
  have hg' : classifierVertexOfMark hX m g₀ ν = g_A :=
    markedVertex_ext ((classifierVertexOfMark_fst hX m g₀ ν).trans hg₁.symm)
      ((bandedGerbeVertexOfMark_snd _ _ _).trans hg₂.symm)
  rw [← hf', ← hg']
  obtain ⟨e, he, hcomm⟩ :=
    homotopyEquiv_of_gerbeSectionComparison hX α hα₀ g fMark gMark hfMark hgMark hc heval
  exact ⟨e, he, hfMark, hgMark, hc, heval, hcomm⟩


set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the given marked source at its specified section in degree at least two. -/
public theorem higherSectionEvaluation
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))
    (v w : (bandedGerbes hX ht A m) _⦋0⦌) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let U := pullback.fst χ (nerveMap φ)
    let f := U.app (op ⦋0⦌) v
    let g := U.app (op ⦋0⦌) w
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g
    let g_slice := unbandedGerbeSliceVertex g
    let a := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    ∀ s : Edge (overcategoryVertex (Edge.id S)) (unbandedGerbeSliceVertex f),
      ∃ e : leftMappingSpace v w ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) a),
        HasSimplicialHomotopyInverse e ∧ IsSectionEvaluation hX (χ := χ) (c₀ := finalBandObject hX ht A)
          (φ := φ) (hφ := faithful_fixedBandForget hX ht A)
          (sectionShape s) (sectionShape_source s) a v w e := by
  intro χ φ U f g S Y g_slice a s
  let B := HomotopyCategory.objEquiv A.X
  let := grpObjOfDiscreteIso hX B A.toGrp (Iso.refl _)
  obtain ⟨ν₀, hν₀⟩ := exists_markOfVertex hX m w
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX Y
  obtain ⟨πY, adjY, -⟩ := hX.exists_geometricMorphism_slice Y
  obtain ⟨qY, hqY, hlimY, πY₁, πY₂, hY₁, hY₂⟩ := exists_binaryProductCone hX Y B.val
  have hTr : IsTruncatedObject 0 (overcategoryVertex πY₁) := by
    rw [← constantSliceTruncatedVertex_val πY adjY B hqY hlimY hY₁ hY₂]
    exact (mem_fullSubcategory_obj_zero _ _).1 (constantSliceTruncatedVertex πY adjY B hqY hlimY hY₁ hY₂).property
  let A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨overcategoryVertex πY₁, (mem_fullSubcategory_obj_zero _ _).2 hTr⟩
  have hAY : A_Y.val = overcategoryVertex πY₁ := rfl
  obtain ⟨qgY, hqgY, hlimgY, πgY₁, πgY₂, hgY₁, hgY₂⟩ :=
    exists_binaryProductCone πY.sourceTopos g_slice A_Y.val
  obtain ⟨bandg, hνg⟩ := exists_gerbeBanding_of_fixedMark hX ht A B (Iso.refl _) m g ν₀
    hqY hlimY hY₁ hY₂ hTr hqgY hlimgY hgY₁ hgY₂
  obtain ⟨μ₀, hμ₀⟩ := exists_markOfVertex hX m v
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX S
  obtain ⟨πS, adjS, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂⟩ := exists_binaryProductCone hX S B.val
  have hTrS : IsTruncatedObject 0 (overcategoryVertex πS₁) := by
    rw [← constantSliceTruncatedVertex_val πS adjS B hqS hlimS hS₁ hS₂]
    exact (mem_fullSubcategory_obj_zero _ _).1 (constantSliceTruncatedVertex πS adjS B hqS hlimS hS₁ hS₂).property
  let A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨overcategoryVertex πS₁, (mem_fullSubcategory_obj_zero _ _).2 hTrS⟩
  have hAS : A_S.val = overcategoryVertex πS₁ := rfl
  obtain ⟨qfS, hqfS, hlimfS, πfS₁, πfS₂, hfS₁, hfS₂⟩ :=
    exists_binaryProductCone πS.sourceTopos (unbandedGerbeSliceVertex f) A_S.val
  obtain ⟨bandf, hμf⟩ := exists_gerbeBanding_of_fixedMark hX ht A B (Iso.refl _) m f μ₀
    hqS hlimS hS₁ hS₂ hTrS hqfS hlimfS hfS₁ hfS₂
  let := discSliceCart hX S
  let := discSliceBraided hX S
  let α := sectionShape s
  have h₀ := sectionShape_source s
  have hu : unbandedGerbeSliceVertex f = SSet.yonedaEquiv (targetPoint ≫ α) := by
    rw [show targetPoint ≫ α = _ from targetPoint_shapeOfEdge s, SSet.yonedaEquiv_const]
  have hf : (unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) := by
    rw [sectionArrow, ← Category.assoc, show targetPoint ≫ α = _ from targetPoint_shapeOfEdge s,
      SSet.const_comp, overcategoryArrow_unbandedGerbeSliceVertex, SSet.yonedaEquiv_const]
  have htS : IsFinal (sliceAt X S) (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
    rw [show UndercategoryMappingFiber.sourcePoint ≫ α = _ from h₀, SSet.yonedaEquiv_const]
    exact isFinal_overcategoryVertex_id S
  have hq : simplicialJoinInr _ _ ≫ qfS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val) := by
    rw [← hu]; exact hqfS
  obtain ⟨D, hD⟩ := exists_pointedFibre_of_banding πS.sourceTopos htS
    (isGerbe_unbandedGerbeSliceVertex hX f) A_S (commGrpInverseImage πS A)
    (constantSliceDiscreteIso πS adjS B A (Iso.refl _) hqS hlimS hS₁ hS₂ A_S hAS) hqfS hlimfS hfS₁ hfS₂
    (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS B A (Iso.refl _) hqS hlimS hS₁ hS₂ A_S hAS)
    bandf hu (edgeOfArrowShape α)
  have hf₂ := (congrArg (fun x ↦ ((pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) x).obj 0)
    hμ₀.symm).trans (bandedGerbeVertexOfMark_snd _ _ _)
  have hg₂ := (congrArg (fun x ↦ ((pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) x).obj 0)
    hν₀.symm).trans (bandedGerbeVertexOfMark_snd _ _ _)
  refine markedEvaluation_of_pointedBanding hX m ht f g πS adjS B A (Iso.refl _)
    hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α h₀ hu hf
    hq hlimfS (πKS₁ := πfS₁.ofEq rfl hu) (by exact hfS₁) hfS₂ D hqgY hlimgY hgY₁ hgY₂ bandg
    v w μ₀ ν₀ rfl hf₂ ?_ rfl hg₂ ?_
  · rw [hD, eqToHom_refl, Category.comp_id]
    exact hμf
  · rw [eqToHom_refl, Category.comp_id]
    exact hνg

set_option backward.isDefEq.respectTransparency false in
/-- HTT 7.2.2.25 for a trivial banded 1-gerbe and every banded target. -/
public theorem circleUniformProductEvaluation
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : CommGrp (discreteObjectsCategory X))
    (v : (circleBandedGerbes hX A : SSet.{u + 1}) _⦋0⦌) :
    let c := HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val
    let p := pullback.fst (relativeCircleMarkingClassifier hX) (nerveMap (Over.forget c))
    let f := p.app (op ⦋0⦌) v.val
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let K := abelianEMTarget hX (0 + 1) A
    ∀ {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (_hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const S) (SSet.const K))
    (_hlim : IsLimitDiagram q)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) K}
    (_h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (_h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q),
    unbandedGerbeSliceVertex f = overcategoryVertex p₁ →
    ∃ s : Edge (overcategoryVertex (Edge.id S)) (unbandedGerbeSliceVertex f),
    ∀ (w : (circleBandedGerbes hX A : SSet.{u + 1}) _⦋0⦌),
    let g := p.app (op ⦋0⦌) w.val
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
    let a := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) (unbandedGerbeSliceVertex g)
    letI := isIso_leftMappingSpaceMap_circleBandedGerbes hX A v w
    let i := asIso (leftMappingSpaceMap (circleBandedGerbes hX A).ι v w)
    ∃ E : leftMappingSpace v w ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) a),
      HasSimplicialHomotopyInverse E ∧
        IsSectionEvaluation hX (φ := Over.forget c) (sectionShape s) (sectionShape_source s) a v.val w.val (i.inv ≫ E) := by
  intro c p f S K q hq hlim p₁ p₂ h₁ h₂ hf
  obtain ⟨s⟩ := suppliedProductSection hX A 0 f hq hlim h₁ h₂ hf
  exact ⟨s, fun w ↦ circleSectionEvaluation hX A v w s⟩

set_option backward.isDefEq.respectTransparency false in
/-- HTT 7.2.2.25 for a trivial banded (m+2)-gerbe and every banded target. -/
public theorem higherUniformProductEvaluation
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))
    (v : (bandedGerbes hX ht A m) _⦋0⦌) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let U := pullback.fst χ (nerveMap φ)
    let f := U.app (op ⦋0⦌) v
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
    let K := abelianEMTarget hX ((m + 1) + 1) A
    ∀ {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (_hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const S) (SSet.const K))
    (_hlim : IsLimitDiagram q)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) K}
    (_h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (_h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q),
    unbandedGerbeSliceVertex f = overcategoryVertex p₁ →
    ∃ s : Edge (overcategoryVertex (Edge.id S)) (unbandedGerbeSliceVertex f),
    ∀ (w : (bandedGerbes hX ht A m) _⦋0⦌),
    let g := U.app (op ⦋0⦌) w
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g
    let g_slice := unbandedGerbeSliceVertex g
    let a := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
      ∃ e : leftMappingSpace v w ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) a),
        HasSimplicialHomotopyInverse e ∧ IsSectionEvaluation hX (χ := χ) (c₀ := finalBandObject hX ht A)
          (φ := φ) (hφ := faithful_fixedBandForget hX ht A)
          (sectionShape s) (sectionShape_source s) a v w e := by
  intro χ φ U f S K q hq hlim p₁ p₂ h₁ h₂ hf
  obtain ⟨s⟩ := suppliedProductSection hX A (m + 1) f hq hlim h₁ h₂ hf
  exact ⟨s, fun w ↦ higherSectionEvaluation hX ht m A v w s⟩
end HigherToposTheory.RelativeBandFunctor
