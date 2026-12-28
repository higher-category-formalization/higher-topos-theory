module

public import HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge
public import HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalMappingSpace
public import HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkings
public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeProductBanding

import LeanFormalizations.Quasicategories.KanReplacement
-- Retain the actual marks before the public circle comparison quantifies its endpoints.
import all HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge
import all HigherToposTheory.Chapter7.BandedGerbeArrowInvariance

import all HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalFixedBandMappingWithMarks
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficient
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift

/-! # HTT Lemma 7.2.2.25 for the canonical product source in positive degrees -/

public section

open HigherToposTheory.BandedGerbeFixedBandBridge
open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeArrowInvariance HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeBandFunctor

/-- The ambient coefficient map of a relative band marking over the final object. -/
noncomputable def fixedBandMarkCoefficientMap
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {t_X : X _⦋0⦌} (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    {A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌}
    (A_comm : CommGrp (discreteObjectsCategory X)) (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {b : RelativeBand hX} (ν : b ⟶ finalBandObject hX ht_X A_comm) :
    HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const b.base)).app (op ⦋0⦌) b.sliceVertex) ⟶
      HomotopyCategory.mk A.val :=
  eqToHom (bandToSource_obj b).symm ≫ (bandToSource hX).map ν ≫
    (bandToSource_finalBandIso hX ht_X A_comm ≪≫ (discreteObjectsInclusion X).mapIso U_A_iso).hom

private theorem homotopyEquiv_of_sectionComparison
    {W M N : SSet.{u + 1}} [W.KanComplex] [M.KanComplex] [N.KanComplex]
    (c : W ⟶ M) (r : W ⟶ N) (hc : HasSimplicialHomotopyInverse c)
    (hr : HasSimplicialHomotopyInverse r) :
    ∃ e : M ⟶ N, HasSimplicialHomotopyInverse e ∧ Nonempty (SSet.Homotopy (c ≫ e) r) := by
  obtain ⟨d, ⟨hd⟩, hd'⟩ := hc
  have hdIso : IsIso (toKanHomotopyCategory.map d) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan d).2 ⟨c, hd', ⟨hd⟩⟩
  have hrIso : IsIso (toKanHomotopyCategory.map r) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan r).2 hr
  refine ⟨d ≫ r, (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (by rw [Functor.map_comp]; infer_instance), ⟨?_⟩⟩
  exact simplicialHomotopyOfCylinder (hd.h ≫ r)
    (by rw [hd.h₀_assoc, Category.assoc]) (by rw [hd.h₁_assoc, Category.id_comp])

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyEquiv_of_gerbeSectionComparison
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {B : Type (u + 1)} [Category.{u + 1} B] {c₀ : B}
    {χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B}
    {S : X _⦋0⦌} (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (g : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌)
    (f_A g_A : (bandedGerbesPullback n χ (Over.forget c₀)) _⦋0⦌)
    (hf_A : (bandedGerbesIncl n χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl n χ (Over.forget c₀)).app (op ⦋0⦌) g_A = g) :
    let q_arr := arrowMappingAmbientToLeftMapping α g ≫
      (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let P := fun c : π₀ (arrowMappingAmbient α g) ↦
      isBandedPullbackSquareComponent n χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c)
    let comparison := bandedGerbesMappingSummandComparison hX n χ (Over.forget c₀) f_A g_A q_arr
    let evaluation := (LeanFormalizations.Quasicategories.componentSubcomplex P).ι ≫
      arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g
    HasSimplicialHomotopyInverse comparison → HasSimplicialHomotopyInverse evaluation →
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e ∧ Nonempty (SSet.Homotopy (comparison ≫ e) evaluation) := by
  intro q_arr P comparison evaluation hc heval
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := inferInstance
  let : (leftMappingSpace (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) g).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hq : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (arrowMappingAmbientToLeftMapping α g) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact trivialKanFibrations_arrowMappingAmbientToLeftMapping α g
  let : Fibration (arrowMappingAmbientToLeftMapping α g) :=
    (HomotopicalAlgebra.fibration_iff _).2 fun _ _ i hi ↦
      hq i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
  let : (arrowMappingAmbient α g).KanComplex :=
    isFibrant_of_fibration (arrowMappingAmbientToLeftMapping α g)
  let : (LeanFormalizations.Quasicategories.componentSubcomplex P : SSet.{u + 1}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
  let : (leftMappingSpace ((bandedGerbesIncl n χ (Over.forget c₀)).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ (Over.forget c₀)).app (op ⦋0⦌) g_A)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.componentSubcomplex (isBandedPullbackSquareComponent
      n χ (Over.forget c₀) f_A g_A) : SSet.{u + 1}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
  let : (leftMappingSpace f_A g_A).KanComplex :=
    isFibrant_of_fibration (leftMappingSpaceBandedGerbesOverArrowIso hX n χ (Over.forget c₀) f_A g_A).hom
  let : (leftMappingSpace S
      ((arrowEndpoint X 0).app (op ⦋0⦌) g)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  exact homotopyEquiv_of_sectionComparison _ _ hc heval

set_option backward.isDefEq.respectTransparency false in
/-- The supplied degree-one banding determines a coefficient marking of
the relative circle apex, followed by the projection of the coefficient
from the base slice. -/
noncomputable def circleMarkOfBanding {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌)
    {A : X.HomotopyCategory} :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let XS := sliceAt X S
    let v := unbandedGerbeSliceVertex f
    ∀ [XS.Quasicategory] [CartesianMonoidalCategory XS.HomotopyCategory]
    (B : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk B.val)]
    {qB : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ XS}
    (hqB : simplicialJoinInr _ _ ≫ qB = coprod.desc (SSet.const v) (SSet.const B.val))
    (hlB : IsLimitDiagram qB)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qB)) v}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qB)) B.val}
    (hp₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qB)
    (hp₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qB)
    (_band : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0 v B hqB hlB hp₁ hp₂)
    (_proj : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk B.val) ⟶ A),
    HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) ⟶ A := by
  intro S XS v hXS cart B grp qB hqB hlB p₁ p₂ hp₁ hp₂ band proj
  exact @relativeCircleApexMarkOfBanding X _ hX f A hXS cart B grp qB hqB hlB p₁ p₂ hp₁ hp₂ band proj

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the literal projection with factor `K(A,1)`, the marked target carries the given
geometric banding, the fixed-band components are precisely the identity-band components, and
the comparison commutes up to simplicial homotopy with section precomposition. -/
theorem exists_relativeCircleMappingSpaceComparison_trivialProduct
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (S : X _⦋0⦌) (g₀ : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    letI := sliceHomotopyCart hX Y
    ∀
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const S) (SSet.const (abelianEMTarget hX 1 A_comm)))
    (hlimK : IsLimitDiagram qK)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (abelianEMTarget hX 1 A_comm)}
    (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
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
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let χ := relativeCircleMarkingClassifier hX
    let c₀ := HomotopyCategory.mk A.val
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := sliceHomotopyCart hX S
    letI := discSliceCart hX S
    letI := discSliceBraided hX S
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    ∃
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X)
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    (πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S)
    (πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val)
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (_hα₁ : targetPoint ≫ α = SSet.const (overcategoryVertex p₁))
    (_hpoint :
       let p := arrowVertexEdge (abelianEMObject hX 1 A_comm).val
       ∃ (s : Edge (overcategoryVertex (Edge.id S)) (overcategoryVertex p₁))
         (i : HomotopyCategory.mk (overcategoryVertex (Edge.id S)) ≅
           HomotopyCategory.mk (πS.inverseImage.app (op ⦋0⦌)
             ((arrowEndpoint X 0).app (op ⦋0⦌) (abelianEMObject hX 1 A_comm).val))),
         (edgeOfArrowShape α).edge = s.edge ∧
         HomotopyCategory.homMk s = i.hom ≫ HomotopyCategory.homMk (p.map πS.inverseImage) ≫
           (eqToIso (SSet.mapHomotopyCategory_obj_mk πS.inverseImage (abelianEMTarget hX 1 A_comm))).inv ≫
           (sliceInverseImageConstantIso πS adjS hqK hlimK h₁ h₂).hom)
    (hu_α : LowDegreeNonabelianCohomologyDim.IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ α)))
    (qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S)
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    (πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α)))
    (πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val)
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (D : PointedSphereFibre πS.sourceTopos 0 (edgeOfArrowShape α)
      (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S)
      (grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)))
    (f_A g_A : (bandedGerbesPullback 1 χ (Over.forget c₀)) _⦋0⦌)
    (hf_A : (bandedGerbesIncl 1 χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl 1 χ (Over.forget c₀)).app (op ⦋0⦌) g_A = g)
    (hg₀ : (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A = g₀),
    letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    let proj := eqToHom (congrArg HomotopyCategory.mk (congrArg
      ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫
          HomotopyCategory.homMk πY₂
    let ν := circleMarkOfBanding hX g₀ A_Y hqgY hlimgY hgY₁ hgY₂ bandg proj
    ((pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A).obj 0 =
      Over.mk (eqToHom (relativeCircleMarkingClassifier_obj hX g₀) ≫ ν) ∧
    eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) v)) hg₀.symm) ≫
      relativeCircleMarkOfVertex hX c₀ g_A = ν ∧
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos 0
          (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S)
          hu_α A_S (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) D.sphere D.pullback D.iso D.isMonHom)
    let q_arr := arrowMappingAmbientToLeftMapping α g ≫
      (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let P_banded := fun c : π₀ (arrowMappingAmbient α g) ↦
      isBandedPullbackSquareComponent 1 χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c)
    let comparison := bandedGerbesMappingSummandComparison hX 1 χ (Over.forget c₀) f_A g_A q_arr
    let evaluation := (LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫
      arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g
    (∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c) ∧
    HasSimplicialHomotopyInverse comparison ∧ HasSimplicialHomotopyInverse evaluation ∧
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e ∧ Nonempty (SSet.Homotopy (comparison ≫ e) evaluation) := by
  intro Y g_slice A A_comm U_A_iso qY hqY hlimY πY₁ πY₂ hY₁ hY₂
    A_Y hAY qK hqK hlimK p₁ p₂ h₁ h₂ qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg g χ c₀
  let := sliceHomotopyCart hX Y
  let := discSliceCart hX S
  let := discSliceBraided hX S
  obtain ⟨πS, adjS, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂⟩ := exists_binaryProductCone hX S A.val
  let A_S := constantSliceTruncatedVertex πS adjS A hqS hlimS hS₁ hS₂
  have hAS := constantSliceTruncatedVertex_val πS adjS A hqS hlimS hS₁ hS₂
  obtain ⟨f₀, hS, α, hα₀, hα₁, hu, hf, ⟨D⟩, hpoint⟩ :=
    exists_trivialGerbeProductBanding_succ hX 0 S A A_comm U_A_iso πS adjS hqS hlimS hS₁ hS₂ A_S hAS hqK hlimK h₁ h₂
  subst S
  let : (sliceAt X ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f₀)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f₀)
  obtain ⟨qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂⟩ :=
    exists_binaryProductCone πS.sourceTopos (SSet.yonedaEquiv (targetPoint ≫ α)) A_S.val
  obtain ⟨hP, hc, heval, -⟩ :=
    canonicalCircleFixedBandMappingSpaceComparison hX f₀ g₀ πS adjS A A_comm U_A_iso
      hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf hqKS hlimKS hKS₁ hKS₂
      D.sphere D.pullback D.iso D.isMonHom hqgY hlimgY hgY₁ hgY₂ bandg
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f₀
  let cartS := sliceHomotopyCart hX S
  let cartY := sliceHomotopyCart hX Y
  let : GrpObj (HomotopyCategory.mk A.val) := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
  let : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
  change unbandedGerbeSliceVertex f₀ = SSet.yonedaEquiv (targetPoint ≫ α) at hu
  have hu_α : LowDegreeNonabelianCohomologyDim.IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ α)) :=
    hu ▸ isGerbe_unbandedGerbeSliceVertex hX f₀
  let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos 0
          (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S)
          hu_α A_S (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) D.sphere D.pullback D.iso D.isMonHom)
  have hqK' : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (unbandedGerbeSliceVertex f₀)) (SSet.const A_S.val) := by
    rw [hu]
    exact hqKS
  let bK := bandK_S.castBase hu.symm hqK'
  let p₀ := eqToHom (congrArg HomotopyCategory.mk (congrArg
    ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) hAS)) ≫ sliceCoefficientProjection πS₁ πS₂
  let proj := eqToHom (congrArg HomotopyCategory.mk (congrArg
    ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫ sliceCoefficientProjection πY₁ πY₂
  let μ := @relativeCircleApexMarkOfBanding X _ hX f₀ _ (quasicategory_simplicialOvercategory _) cartS
    A_S _ qKS hqK' hlimKS (πKS₁.ofEq rfl hu.symm) πKS₂ (by exact hKS₁) hKS₂ bK p₀
  let ν := @relativeCircleApexMarkOfBanding X _ hX g₀ _ (quasicategory_simplicialOvercategory _) cartY
    A_Y _ qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg proj
  let f_A := relativeCircleVertexOfApexMark hX f₀ μ
  let g_A := relativeCircleVertexOfApexMark hX g₀ ν
  let hf_A := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·)
    (bandedGerbeVertexOfMark_fst χ f₀ (eqToHom (relativeCircleMarkingClassifier_obj hX f₀) ≫ μ))).trans hf
  let hg_A := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·)
    (bandedGerbeVertexOfMark_fst χ g₀ (eqToHom (relativeCircleMarkingClassifier_obj hX g₀) ≫ ν))).trans
      (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm
  refine ⟨πS, adjS, qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂, A_S, hAS, α, hα₀, hα₁, hpoint,
    hu_α, qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂, D, f_A, g_A, hf_A, hg_A,
    bandedGerbeVertexOfMark_fst χ g₀ (eqToHom (relativeCircleMarkingClassifier_obj hX g₀) ≫ ν),
    bandedGerbeVertexOfMark_snd χ g₀ (eqToHom (relativeCircleMarkingClassifier_obj hX g₀) ≫ ν),
    relativeCircleMarkOfVertex_vertexOfApexMark hX g₀ ν, hP, hc, heval, ?_⟩
  exact homotopyEquiv_of_gerbeSectionComparison hX α hα₀ g f_A g_A hf_A hg_A hc heval

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the literal projection with factor `K(A,m+2)`, the marked target carries the given
geometric banding, the fixed-band components are precisely the identity-band components, and
the comparison commutes up to simplicial homotopy with section precomposition. -/
theorem exists_relativeBandMappingSpaceComparison_trivialProduct_withMarking
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {t_X : X _⦋0⦌} (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (S : X _⦋0⦌) (g₀ : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    letI := sliceHomotopyCart hX Y
    ∀
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (_hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const S) (SSet.const (abelianEMTarget hX (m + 2) A_comm)))
    (_hlimK : IsLimitDiagram qK)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (abelianEMTarget hX (m + 2) A_comm)}
    (_h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (_h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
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
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let χ := relativeBandFunctor hX m
    let c₀ := finalBandObject hX ht_X A_comm
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := sliceHomotopyCart hX S
    letI := discSliceCart hX S
    letI := discSliceBraided hX S
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    ∃
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X)
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    (πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S)
    (πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val)
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (_hα₁ : targetPoint ≫ α = SSet.const (overcategoryVertex p₁))
    (hu_α : LowDegreeNonabelianCohomologyDim.IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ α)))
    (qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S)
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    (πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α)))
    (πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val)
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (D : PointedSphereFibre πS.sourceTopos (m + 1) (edgeOfArrowShape α)
      (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S)
      (grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)))
    (f_A g_A : (bandedGerbesPullback (m + 2) χ (Over.forget c₀)) _⦋0⦌)
    (hf_A : (bandedGerbesIncl (m + 2) χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl (m + 2) χ (Over.forget c₀)).app (op ⦋0⦌) g_A = g)
    (ν : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk g₀) ⟶ c₀),
    letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    let D_g := gerbeBandDescentData hX m g₀
    let β := (D_g.markingOfBanding hqgY hlimgY hgY₁ hgY₂ bandg).hom ≫ eqToHom (congrArg HomotopyCategory.mk hAY)
    let ν' := eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk g₀))
      (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ ν
    (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A = g₀ ∧
    ((pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A).obj 0 = Over.mk ν' ∧
    (fixedBandMarkCoefficientMap hX ht_X A_comm U_A_iso ν =
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const Y)) β ≫
        (eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫
          HomotopyCategory.homMk πY₂)) ∧
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1)
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos (m + 1)
          (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S)
          hu_α A_S (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) D.sphere D.pullback D.iso D.isMonHom)
    let q_arr := arrowMappingAmbientToLeftMapping α g ≫
      (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let P_banded := fun c : π₀ (arrowMappingAmbient α g) ↦
      isBandedPullbackSquareComponent (m + 2) χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c)
    let comparison := bandedGerbesMappingSummandComparison hX (m + 2) χ (Over.forget c₀) f_A g_A q_arr
    let evaluation := (LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫
      arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g
    (∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c) ∧
    HasSimplicialHomotopyInverse comparison ∧ HasSimplicialHomotopyInverse evaluation ∧
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e ∧ Nonempty (SSet.Homotopy (comparison ≫ e) evaluation) := by
  intro Y g_slice A A_comm U_A_iso qY hqY hlimY πY₁ πY₂ hY₁ hY₂
    A_Y hAY qK hqK hlimK p₁ p₂ h₁ h₂ qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg g χ c₀
  let := discSliceCart hX S
  let := discSliceBraided hX S
  obtain ⟨πS, adjS, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂⟩ := exists_binaryProductCone hX S A.val
  let A_S := constantSliceTruncatedVertex πS adjS A hqS hlimS hS₁ hS₂
  have hAS := constantSliceTruncatedVertex_val πS adjS A hqS hlimS hS₁ hS₂
  obtain ⟨f₀, hS, α, hα₀, hα₁, hu, hf, ⟨D⟩⟩ :=
    exists_trivialGerbeProductBanding hX m S A A_comm U_A_iso πS adjS hqS hlimS hS₁ hS₂ A_S hAS hqK hlimK h₁ h₂
  subst S
  let : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀)
  obtain ⟨qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂⟩ :=
    exists_binaryProductCone πS.sourceTopos (SSet.yonedaEquiv (targetPoint ≫ α)) A_S.val
  obtain ⟨μ, ν, -, hν, hP, hc, heval, -⟩ :=
    exists_canonicalFixedBandMappingSpaceComparison hX m ht_X f₀ g₀ πS adjS A A_comm U_A_iso
      hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf hqKS hlimKS hKS₁ hKS₂
      D.sphere D.pullback D.iso D.isMonHom hqgY hlimgY hgY₁ hgY₂ bandg
  let f_A := classifierVertexOfMark hX m f₀ μ
  let g_A := classifierVertexOfMark hX m g₀ ν
  let hf_A := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
    (classifierVertexOfMark_fst hX m f₀ μ)).trans hf
  let hg_A := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
    (classifierVertexOfMark_fst hX m g₀ ν)).trans (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm
  refine ⟨πS, adjS, qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂, A_S, hAS, α, hα₀, hα₁,
    hu ▸ isGerbe_unbandedGerbeSliceVertex hX f₀, qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂,
    D, f_A, g_A, hf_A, hg_A, ν, classifierVertexOfMark_fst hX m g₀ ν,
    bandedGerbeVertexOfMark_snd _ _ _, hν, hP, hc, heval, ?_⟩
  exact homotopyEquiv_of_gerbeSectionComparison hX α hα₀ g f_A g_A hf_A hg_A hc heval

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical fixed-band comparison for the actual product projection with factor
`K(A,m+2)` and an arbitrary target gerbe with its specified geometric banding. -/
theorem exists_relativeBandMappingSpaceComparison_trivialProduct
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {t_X : X _⦋0⦌} (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (S : X _⦋0⦌) (g₀ : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    letI := sliceHomotopyCart hX Y
    ∀
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (_hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const S) (SSet.const (abelianEMTarget hX (m + 2) A_comm)))
    (_hlimK : IsLimitDiagram qK)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (abelianEMTarget hX (m + 2) A_comm)}
    (_h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (_h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (_bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) (m + 1)
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂),
    let χ := relativeBandFunctor hX m
    let c₀ := finalBandObject hX ht_X A_comm
    ∃ (f_A g_A : (bandedGerbesPullback (m + 2) χ (Over.forget c₀)) _⦋0⦌),
      (bandedGerbesIncl (m + 2) χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex p₁) ∧
      (bandedGerbesIncl (m + 2) χ (Over.forget c₀)).app (op ⦋0⦌) g_A =
        (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice ∧
      ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S
          ((arrowEndpoint X 0).app (op ⦋0⦌) ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)),
        HasSimplicialHomotopyInverse e := by
  intro Y g_slice A A_comm U_A_iso qY hqY hlimY πY₁ πY₂ hY₁ hY₂
    A_Y hAY qK hqK hlimK p₁ p₂ h₁ h₂ qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg χ c₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, α, _, hα₁, _, _, _, _, _, _, _, _, _,
    f_A, g_A, hf_A, hg_A, _, _, _, _, _, _, _, e, he, _⟩ :=
    exists_relativeBandMappingSpaceComparison_trivialProduct_withMarking hX m ht_X S g₀ A A_comm U_A_iso
      hqY hlimY hY₁ hY₂ A_Y hAY hqK hlimK h₁ h₂ hqgY hlimgY hgY₁ hgY₂ bandg
  refine ⟨f_A, g_A, ?_, hg_A, e, he⟩
  rw [hf_A, sectionArrow, ← Category.assoc, hα₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

end HigherToposTheory.RelativeBandFunctor
