module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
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

/-! # The trivial-source step of HTT Theorem 7.2.2.26 -/

public section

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

private theorem markedVertex_ext {C : SSet.{u + 1}} {B : Type (u + 1)} [Category.{u + 1} B]
    {χ : C ⟶ nerve B} {c : B} {v w : (pullback χ (nerveMap (Over.forget c))) _⦋0⦌}
    (h₁ : (pullback.fst χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v =
      (pullback.fst χ (nerveMap (Over.forget c))).app (op ⦋0⦌) w)
    (h₂ : ((pullback.snd χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v).obj 0 =
      ((pullback.snd χ (nerveMap (Over.forget c))).app (op ⦋0⦌) w).obj 0) : v = w := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h₁
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact nerveEquiv.injective h₂

private theorem contractible_of_finalTotal
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {B : Type (u + 1)} [Category.{u + 1} B]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (c : B)
    {f_A v : (bandedGerbesPullback n χ (Over.forget c)) _⦋0⦌} {S T : X _⦋0⦌}
    (hg : IsFinal X T) (e : leftMappingSpace f_A v ⟶ leftMappingSpace S T)
    (he : HasSimplicialHomotopyInverse e) :
    HigherToposTheory.IsWeaklyContractible (leftMappingSpace f_A v) := by
  let p := bandedGerbesTarget n χ (Over.forget c)
  let : InnerFibration p :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
      (isRightFibration_bandedGerbesTarget hX n χ _ (fiberedInGroupoids_over_forget c))).1.innerFibration
  let : (bandedGerbesPullback n χ (Over.forget c)).Quasicategory := quasicategory_of_innerFibration p
  let : (leftMappingSpace f_A v).KanComplex := leftMappingSpace_kanComplex _ _
  let : (leftMappingSpace S T).KanComplex :=
    leftMappingSpace_kanComplex _ _
  rw [isWeaklyContractible_iff_shared]
  exact (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map e
    ((isIso_toKanHomotopyCategory_map_iff_of_kan e).2 he)).2
      ((isWeaklyContractible_iff_rlp_monomorphisms _).2
        (leftMappingSpace_terminal_rlp_of_isFinal S _ hg))

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a geometrically marked target with final total space, the prescribed projection
`S × K(A,m+2) → S` admits a banding whose mapping space into that very target is contractible.
The two pullback coordinates and the coefficient equation specify the target independently
of the product and of all choices made in the comparison of Lemma 7.2.2.25. -/
theorem exists_trivialProduct_isWeaklyContractible_leftMappingSpace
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
    ∀ (g_A : (bandedGerbes hX ht_X A_comm m) _⦋0⦌)
      (ν : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk g₀) ⟶ c₀),
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    let D_g := gerbeBandDescentData hX m g₀
    let β := (D_g.markingOfBanding hqgY hlimgY hgY₁ hgY₂ bandg).hom ≫ eqToHom (congrArg HomotopyCategory.mk hAY)
    let ν' := eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk g₀))
      (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ ν
    (pullback.fst χ (nerveMap (fixedBandForget hX ht_X A_comm))).app (op ⦋0⦌) g_A = g₀ →
    ((pullback.snd χ (nerveMap (fixedBandForget hX ht_X A_comm))).app (op ⦋0⦌) g_A).obj 0 = Over.mk ν' →
    (fixedBandMarkCoefficientMap hX ht_X A_comm U_A_iso ν =
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const Y)) β ≫
        (eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫
          HomotopyCategory.homMk πY₂)) →
    IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) g) →
    ∃ f_A : (bandedGerbes hX ht_X A_comm m) _⦋0⦌,
      (bandedGerbesIncl (m + 2) χ (fixedBandForget hX ht_X A_comm)).app (op ⦋0⦌) f_A =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex p₁) ∧
      HigherToposTheory.IsWeaklyContractible (leftMappingSpace f_A g_A) := by
  intro Y g_slice A A_comm U_A_iso qY hqY hlimY πY₁ πY₂ hY₁ hY₂
    A_Y hAY qK hqK hlimK p₁ p₂ h₁ h₂ qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg g χ c₀
    g_A ν D_g β ν' hfst hsnd hν hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, α, _, hα₁, _, _, _, _, _, _, _, _, _,
    f_A, v, hf_A, _, μ, hv₁, hv₂, hμ, _, _, _, e, he, _⟩ :=
    exists_relativeBandMappingSpaceComparison_trivialProduct_withMarking hX m ht_X S g₀ A A_comm U_A_iso
      hqY hlimY hY₁ hY₂ A_Y hAY hqK hlimK h₁ h₂ hqgY hlimgY hgY₁ hgY₂ bandg
  refine ⟨f_A, ?_, ?_⟩
  · refine hf_A.trans ?_
    rw [sectionArrow, ← Category.assoc, hα₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hmark : μ = ν :=
    (exists_canonicalFixedMark_forBanding hX ht_X A_comm A U_A_iso m g₀
      hqY hlimY hY₁ hY₂ A_Y hAY hqgY hlimgY hgY₁ hgY₂ bandg).unique hμ hν
  subst μ
  have hv : v = g_A := markedVertex_ext (hv₁.trans hfst.symm) (hv₂.trans hsnd.symm)
  rw [← hv]
  exact contractible_of_finalTotal hX χ c₀ hg e he

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Contractibility for two specified marked vertices. The section and its pointed
sphere fibre describe the trivialization, so this also applies after transporting
the product presentation to a marked source in a Čech diagram. -/
theorem isWeaklyContractible_leftMappingSpace_of_pointedBanding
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
    IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) g) →
    HigherToposTheory.IsWeaklyContractible (leftMappingSpace f_A g_A) := by
  intro S Y g_slice _ _ _ _ πS adjS A A_comm U_A_iso qS hqS hlimS πS₁ πS₂ hS₁ hS₂
    qY hqY hlimY πY₁ πY₂ hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf qKS hqKS hlimKS πKS₁ πKS₂
    hKS₁ hKS₂ D qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg hu_α ht_α bandK_S hqK' bK
    D_f D_g c₀ β₀ β₁ χ φ g f_A g_A μ ν hf₁ hf₂ hμ hg₁ hg₂ hν hg
  obtain ⟨_, hc, heval, _⟩ := canonicalFixedBandMappingSpaceComparison hX m ht_X f₀ g₀ πS adjS
    A A_comm U_A_iso hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf
    hqKS hlimKS hKS₁ hKS₂ D.sphere D.pullback D.iso D.isMonHom hqgY hlimgY hgY₁ hgY₂ bandg μ ν hμ hν
  let fMark := classifierVertexOfMark hX m f₀ μ
  let gMark := classifierVertexOfMark hX m g₀ ν
  let hfMark := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
    (classifierVertexOfMark_fst hX m f₀ μ)).trans hf
  let hgMark := (congrArg ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) ·)
    (classifierVertexOfMark_fst hX m g₀ ν)).trans (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm
  obtain ⟨e, he, _⟩ :=
    homotopyEquiv_of_gerbeSectionComparison hX α hα₀ g fMark gMark hfMark hgMark hc heval
  have hf' : classifierVertexOfMark hX m f₀ μ = f_A :=
    markedVertex_ext ((classifierVertexOfMark_fst hX m f₀ μ).trans hf₁.symm)
      ((bandedGerbeVertexOfMark_snd _ _ _).trans hf₂.symm)
  have hg' : classifierVertexOfMark hX m g₀ ν = g_A :=
    markedVertex_ext ((classifierVertexOfMark_fst hX m g₀ ν).trans hg₁.symm)
      ((bandedGerbeVertexOfMark_snd _ _ _).trans hg₂.symm)
  rw [← hf', ← hg']
  exact contractible_of_finalTotal hX χ c₀ hg e he

set_option backward.isDefEq.respectTransparency false in
private theorem circleMark_snd {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {A : X.HomotopyCategory}
    {a : (relativeCircleMarks hX A) _⦋0⦌}
    {f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌}
    (hf : (pullback.fst (relativeCircleMarkingClassifier hX) (nerveMap (Over.forget A))).app
      (op ⦋0⦌) a = f)
    {μ : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) ⟶ A}
    (hμ : eqToHom (congrArg (fun v ↦ HomotopyCategory.mk
      ((relativeCircleApexMap hX).app (op ⦋0⦌) v)) hf.symm) ≫ relativeCircleMarkOfVertex hX A a = μ) :
    ((pullback.snd (relativeCircleMarkingClassifier hX) (nerveMap (Over.forget A))).app
      (op ⦋0⦌) a).obj 0 = Over.mk (eqToHom (relativeCircleMarkingClassifier_obj hX f) ≫ μ) := by
  subst f μ
  dsimp only [relativeCircleMarkOfVertex]
  have aux {x y : X.HomotopyCategory} (p : Over A) (h : x = y) (k : y = p.left) :
      p = Over.mk (eqToHom h ≫ eqToHom k ≫ p.hom) := by
    subst x y
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  rw [eqToHom_refl, Category.id_comp]
  exact aux _ _ _

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- In degree one the literal product admits a circle mark with contractible mapping
space to the specified geometrically marked target with final total space. -/
theorem exists_trivialCircleProduct_isWeaklyContractible_leftMappingSpace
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
    (_hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const S) (SSet.const (abelianEMTarget hX 1 A_comm)))
    (_hlimK : IsLimitDiagram qK)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (abelianEMTarget hX 1 A_comm)}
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
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂),
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let χ := relativeCircleMarkingClassifier hX
    let c₀ := HomotopyCategory.mk A.val
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    let proj := eqToHom (congrArg HomotopyCategory.mk (congrArg
      ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πY₁)) ≫
          HomotopyCategory.homMk πY₂
    let ν := circleMarkOfBanding hX g₀ A_Y hqgY hlimgY hgY₁ hgY₂ bandg proj
    ∀ (g_A : (relativeCircleMarks hX c₀) _⦋0⦌)
      (hg₀ : (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A = g₀),
    eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) v)) hg₀.symm) ≫
      relativeCircleMarkOfVertex hX c₀ g_A = ν →
    IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) g) →
    ∃ f_A : (relativeCircleMarks hX c₀) _⦋0⦌,
      (bandedGerbesIncl 1 χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex p₁) ∧
      HigherToposTheory.IsWeaklyContractible (leftMappingSpace f_A g_A) := by
  intro Y g_slice A A_comm U_A_iso qY hqY hlimY πY₁ πY₂ hY₁ hY₂
    A_Y hAY qK hqK hlimK p₁ p₂ h₁ h₂ qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg g χ c₀
    proj ν g_A hg₀ hν hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, α, _, hα₁, _, _, _, _, _, _, _, _, _, _,
    f_A, v, hf_A, _, hv₀, hv, _, _, _, _, e, he, _⟩ :=
    exists_relativeCircleMappingSpaceComparison_trivialProduct hX S g₀ A A_comm
      U_A_iso hqY hlimY hY₁ hY₂ A_Y hAY hqK hlimK h₁ h₂ hqgY hlimgY hgY₁ hgY₂ bandg
  refine ⟨f_A, ?_, ?_⟩
  · rw [hf_A, sectionArrow, ← Category.assoc, hα₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hvg : v = g_A :=
    markedVertex_ext (hv₀.trans hg₀.symm) (hv.trans (circleMark_snd hX hg₀ hν).symm)
  rw [← hvg]
  exact contractible_of_finalTotal hX χ c₀ hg e he

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The raw circle-mark mapping space between two specified geometric endpoints
is contractible when the source has the indicated pointed presentation and the
target has final total space. No condition on other raw marks is needed. -/
theorem isWeaklyContractible_leftMappingSpace_of_pointedCircleBanding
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
    IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) g) →
    HigherToposTheory.IsWeaklyContractible (leftMappingSpace f_A g_A) := by
  intro S Y g_slice _ _ _ _ πS adjS A A_comm U_A_iso qS hqS hlimS πS₁ πS₂ hS₁ hS₂
    qY hqY hlimY πY₁ πY₂ hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf qKS hqKS hlimKS πKS₁ πKS₂
    hKS₁ hKS₂ D qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg hu_α ht_α bandK_S hqK' bK
    p₀ p₁ μ ν χ c₀ g f_A g_A hf₀ hg₀ hμ hν hg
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
  obtain ⟨e, he, _⟩ :=
    homotopyEquiv_of_gerbeSectionComparison hX α hα₀ g fMark gMark hfMark hgMark hc heval
  have hf' : fMark = f_A :=
    markedVertex_ext (hf₁.trans hf₀.symm)
      ((bandedGerbeVertexOfMark_snd _ _ _).trans (circleMark_snd hX hf₀ hμ).symm)
  have hg' : gMark = g_A :=
    markedVertex_ext (hg₁.trans hg₀.symm)
      ((bandedGerbeVertexOfMark_snd _ _ _).trans (circleMark_snd hX hg₀ hν).symm)
  rw [← hf', ← hg']
  exact contractible_of_finalTotal hX χ c₀ hg e he

end HigherToposTheory.RelativeBandFunctor
