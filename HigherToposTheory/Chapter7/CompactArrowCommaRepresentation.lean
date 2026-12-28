module

public import HigherToposTheory.Chapter7.CompactArrowCommaCore

import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import LeanFormalizations.Quasicategories.SectionSpaceLimits

/-!
# Representability of the fixed-target compact comma core

The source of the universal compact pullback family preserves small colimits. Testing the
source against a fixed target gives the pullback of a representable right fibration along
this left adjoint. The original compact comma core is therefore represented by a single
map over the parameter category.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open HigherToposTheory.SliceClassification (sliceOver sliceProj)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal arrowEndpoint leftJoinExtensions
  leftJoinExtensionsProjection quasicategory_leftJoinExtensions rightFibrations
  rightFibrations_leftJoinExtensionsProjection sectionSpacePostcomposeNatTrans)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem preservesSmallColimits_compactArrowSource
    {Y Z : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (m : Z ⟶ (arrowClassPullbackSubcategory (etaleLocallyConstantCompactArrows Y)).toSSet)
    (hm : PreservesSmallColimits.{u}
      (m ≫ arrowClassPullbackTarget (etaleLocallyConstantCompactArrows Y))) :
    PreservesSmallColimits.{u} (m ≫ compactArrowClassifierSource) := by
  intro K _ c hc
  let L := etaleLocallyConstantCompactArrows Y
  let A := arrowClassPullbackSubcategory L
  let α := c ≫ m ≫ A.ι ≫ (arrowClassFullSubcategory L).ι
  have hα : IsCartesianTransformation α := by
    apply (isCartesianTransformation_iff_cartesianEdges α).2
    intro e
    have h := isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (e ≫ c ≫ m)
    have hY₀ := isCartesianFibration_arrowTarget_iff_cospanLimits.1
      (EtaleSliceFibration.isCartesianFibration_targetEval hY)
    have hC := (isCartesianEdge_arrowClassTarget_iff
      (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY) hY₀
      ((e ≫ c ≫ m) ≫ A.ι)).1 h
    apply (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2
    simpa only [α, Category.assoc] using hC
  have ht : IsColimitDiagram (α ≫ arrowEndpoint Y 1) := by
    have hEq : α ≫ arrowEndpoint Y 1 = c ≫ m ≫ arrowClassPullbackTarget L := by
      dsimp only [α, arrowClassPullbackTarget, arrowClassTarget]
      simp only [Category.assoc]
      rfl
    exact (congrArg IsColimitDiagram hEq).mpr (hm c hc)
  have hb : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) :=
    (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ by
      rw [← Category.assoc]
      exact (isCartesianTransformation_iff_cartesianEdges _).1 hα _
  have hEq : α ≫ arrowEndpoint Y 0 = c ≫ m ≫ compactArrowClassifierSource := by
    change (c ≫ m ≫ A.ι ≫ (arrowClassFullSubcategory L).ι) ≫ arrowEndpoint Y 0 = _
    simp only [Category.assoc]
    rfl
  exact (congrArg IsColimitDiagram hEq).mp
    ((hY.isColimitDiagram_iff_isCartesianTransformation ht hb).2 hα)

private theorem leftJoinProjection_preservesSmallColimits {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (b : (Δ[0] : SSet.{u + 1}) ⟶ Y) :
    PreservesSmallColimits.{u} (leftJoinExtensionsProjection b) := by
  intro K _ c hc
  let i := simplicialOvercategoryIsoShared b
  let : (leftJoinExtensions b).Quasicategory := quasicategory_leftJoinExtensions b
  let : (simplicialOvercategory b).Quasicategory := quasicategory_simplicialOvercategory b
  have he : categoricalEquivalences i.inv := categoricalEquivalences.of_isIso _
  have hc' := (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc
  have hp := preservesSmallColimits_simplicialOvercategoryProjection hY.admitsSmallColimits b _ hc'
  have hi : i.inv ≫ simplicialOvercategoryProjection b = leftJoinExtensionsProjection b := by
    rw [← simplicialOvercategoryIsoShared_projection b, Iso.inv_hom_id_assoc]
  have h : (c ≫ i.inv) ≫ simplicialOvercategoryProjection b =
      c ≫ leftJoinExtensionsProjection b :=
    (Category.assoc _ _ _).trans (congrArg (c ≫ ·) hi)
  exact (congrArg IsColimitDiagram h).mp hp

private theorem isInfinityTopos_leftJoinPoint {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (b : (Δ[0] : SSet.{u + 1}) ⟶ Y) :
    IsInfinityTopos.{u, u + 1} (leftJoinExtensions b) := by
  have hb : b = SSet.const (SSet.yonedaEquiv b) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  rw [hb]
  let : (leftJoinExtensions
      (SSet.const (X := (Δ[0] : SSet.{u + 1})) (SSet.yonedaEquiv b))).Quasicategory :=
    quasicategory_leftJoinExtensions _
  exact (isInfinityTopos_simplicialOvercategory hY (SSet.yonedaEquiv b)).of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (simplicialOvercategoryIsoShared _).hom)

private theorem categoricalEquivalence_fst_pullback_rightFibration
    {A B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    {p : A ⟶ B} {g : C ⟶ B} (hp : IsRightFibration p) (hg : categoricalEquivalences g) :
    categoricalEquivalences (pullback.fst p g) := by
  have hi := quasicategoryIsofibrations_of_isRightFibration hp
  have h : IsPullback p (𝟙 A) (𝟙 B) p := IsPullback.of_vert_isIso ⟨by simp⟩
  exact categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback _ _).flip h
    hi hi (by simp) (by simp) hg (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
    pullback.condition rfl

/-- The Cartesian restriction of the original fixed-target compact comma is a representable
right fibration over the parameter category. -/
theorem isRepresentableRightFibration_compactArrowCommaCoreBase
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    IsRepresentableRightFibration (compactArrowCommaCoreBase F) := by
  let L := etaleLocallyConstantCompactArrows Y
  let V := (arrowClassPullbackSubcategory L).toSSet
  let p : V ⟶ Y := arrowClassPullbackTarget L
  let a : V ⟶ Y := compactArrowClassifierSource
  let s : sliceOver F ⟶ Y := sliceProj F
  have hL := isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY
  have hp := isRightFibration_arrowClassPullbackTarget hL
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1 (EtaleSliceFibration.isCartesianFibration_targetEval hY))
  let hpR := (isRightFibration_iff_rightFibrations p).1 hp
  let : InnerFibration p := hp.innerFibration
  let : V.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨B, hB⟩ := exists_classifyingObject_etaleLocallyConstantCompactArrows hY
  obtain ⟨x, _, hx⟩ := (isClassifyingObject_iff_sliceRepresentative hL
    (EtaleSliceFibration.isCartesianFibration_targetEval hY) B).1 hB
  let Z := rightFibrationBaseSlice p x
  let m : Z ⟶ Over.mk p := rightFibrationSliceRepresentative p hpR x
  let f := m.left ≫ a
  have hZtop : IsInfinityTopos.{u, u + 1} Z.left :=
    isInfinityTopos_leftJoinPoint hY ((SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ V) ≫ p)
  let : Z.left.Quasicategory := hZtop.quasicategory_ambient
  have hZrf : rightFibrations Z.hom := rightFibrations_leftJoinExtensionsProjection _
  have hm : categoricalEquivalences m.left :=
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence m hZrf hpR).1 hx).categoricalEquivalences
  have hmp : PreservesSmallColimits.{u} (m.left ≫ p) := by
    have hw : m.left ≫ p = Z.hom := m.w
    intro K _ c hc
    have h := leftJoinProjection_preservesSmallColimits hY
      ((SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ V) ≫ p) (K := K) c hc
    exact (congrArg (fun v : Z.left ⟶ Y ↦ IsColimitDiagram (c ≫ v)) hw).mpr h
  have hf : PreservesSmallColimits.{u} f := preservesSmallColimits_compactArrowSource hY m.left hmp
  obtain ⟨G, hG⟩ := hZtop.exists_rightAdjoint hY hf
  let Q := pullback a s
  let q : Q ⟶ V := pullback.fst a s
  let R := pullback q m.left
  let r : R ⟶ Q := pullback.fst q m.left
  let t : R ⟶ Z.left := pullback.snd q m.left
  have hQ : IsPullback q (pullback.snd a s) a s := IsPullback.of_hasPullback _ _
  have hR : IsPullback r t q m.left := IsPullback.of_hasPullback _ _
  have hRs : IsPullback (r ≫ pullback.snd a s) t s f := hR.paste_horiz hQ.flip
  obtain ⟨ht, z, hz⟩ := IntervalCorrespondence.preservesRepresentableRightFibrations_of_leftAdjoint
    hG hRs (isRepresentableRightFibration_pointOvercategory F)
  let : InnerFibration t := ht.innerFibration
  let : R.Quasicategory := quasicategory_of_innerFibration t
  have hs : IsRightFibration s := isRightFibration_simplicialOvercategoryProjection _
  have hq : IsRightFibration q := (isRightFibration_iff_rightFibrations _).2
    (rightFibrations.of_isPullback hQ.flip ((isRightFibration_iff_rightFibrations _).1 hs))
  let : InnerFibration q := hq.innerFibration
  let : Q.Quasicategory := quasicategory_of_innerFibration q
  have hr : categoricalEquivalences r := categoricalEquivalence_fst_pullback_rightFibration hq hm
  have hzQ := (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hr z).1 hz
  obtain ⟨i, _⟩ := exists_compactArrowCommaCoreClassifierPullbackIso hY F
  exact ⟨isRightFibration_compactArrowCommaCoreBase hY F, _, hzQ.map_iso i.symm⟩

/-- One representative of the fixed-target compact comma core works on every probe
over the parameter category. All comparisons are induced by the same map over the base. -/
theorem exists_compactArrowCommaCore_sectionRepresentative
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    ∃ x : compactArrowCommaCore F _⦋0⦌,
      RightFibrationSectionEquivalence
        (rightFibrationSliceRepresentative (compactArrowCommaCoreBase F)
          ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_compactArrowCommaCoreBase hY F)) x) := by
  let p := compactArrowCommaCoreBase F
  have hp := isRightFibration_compactArrowCommaCoreBase hY F
  let hpR := (isRightFibration_iff_rightFibrations p).1 hp
  let : InnerFibration p := hp.innerFibration
  let : (compactArrowCommaCore F).Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨_, x, hx⟩ := isRepresentableRightFibration_compactArrowCommaCoreBase hY F
  let m := rightFibrationSliceRepresentative p hpR x
  have hm : RightFibrationPointwiseEquivalence m :=
    (isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative p hpR x).1 hx
  exact ⟨x, ((rightFibrationPointwiseEquivalence_tfae m
    (rightFibrations_leftJoinExtensionsProjection _) hpR).out 1 3).1 hm⟩

/-- The comparison for the fixed-target compact comma core is a natural transformation
on all simplicial probes over the base, with homotopy equivalences at every probe. -/
theorem exists_compactArrowCommaCore_naturalSectionEquivalence
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    ∃ (x : compactArrowCommaCore F _⦋0⦌)
      (m : rightFibrationBaseSlice (compactArrowCommaCoreBase F) x ⟶
        Over.mk (compactArrowCommaCoreBase F)),
      ∀ A : (Over Y)ᵒᵖ,
        HasSimplicialHomotopyInverse
          ((sectionSpacePostcomposeNatTrans _ _ m.left m.w).app A) := by
  obtain ⟨x, hx⟩ := exists_compactArrowCommaCore_sectionRepresentative hY F
  refine ⟨x, rightFibrationSliceRepresentative _ _ x, fun A ↦ (hx A.unop).2.2⟩

end

end HigherToposTheory
