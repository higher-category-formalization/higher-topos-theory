module

import HigherToposTheory.Chapter5.IndAmbientArrowsPlacement
public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.IndAmbientUniversalProperty
import all HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion
import all HigherToposTheory.Chapter5.IndUniversalPropertyFixedAmbient
import all HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
import all HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import HigherToposTheory.Chapter5.IndDegreewiseSmallMappingSpaces
import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.CompactPresheafInd
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
import all HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
import HigherToposTheory.Chapter4.RelativeColimitInvariance

/-!
# Simpson's characterizations of presentability

[HTT Theorem 5.5.1.1, April 2017, pp. 457–460](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=475).
The original presheaf value universe and small diagram universe are fixed
when enlarging the common ambient simplicial universe.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (quasicategory_ulift_iff quasicategory_op IsKappaSmall fullyFaithfulSSetULift rightMappingSpace
    rightMappingSpaceMap rightMappingSpace_kanComplex)
open scoped Simplicial CategoryTheory.Prod

universe u v w b

namespace HigherToposTheory

noncomputable section

open IndAmbient (ambientInd ambientSource ambientYoneda lift liftCone liftCone_diagram
  liftCone_point lift_const shrinkLiftIso descendCone liftCone_descendCone isColimitDiagram_liftCone_iff)

set_option linter.checkUnivs false in
/-- Clause (2) of HTT Theorem 5.5.1.1, with the full compact subcategory at
every small regular rank. -/
@[expose] def HasColimitsInAllCompactSubcategories
    (C : SSet.{max (u + 1) w}) : Prop :=
  IsIndAccessibleQuasicategory.{u,w} C ∧
    ∀ κ : Cardinal.{u}, κ.IsRegular →
      IsKappaClosed (smallKappaCompactObjects.{max (u + 1) w,u,u} C κ).toSSet κ

set_option linter.checkUnivs false in
/-- Clause (3) of HTT Theorem 5.5.1.1, with the same rank in the
accessibility and compact-colimit conditions. -/
@[expose] def HasColimitsInAccessibleCompactSubcategory
    (C : SSet.{max (u + 1) w}) : Prop :=
  ∃ κ : Cardinal.{u}, κ.IsRegular ∧ IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ ∧
    IsKappaClosed (smallKappaCompactObjects.{max (u + 1) w,u,u} C κ).toSSet κ

/-- Clause (6) of HTT Theorem 5.5.1.1. The specified set indexes a full
subcategory of the original category, and generation is witnessed by a
single small colimit diagram for each object. -/
@[expose] def HasCompactColimitGenerators (C : SSet.{b}) : Prop :=
  (∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) ∧
    PresheafAmbient.AdmitsSmallColimits.{u} C ∧
    ∃ (κ : Cardinal.{u}) (_ : κ.IsRegular) (S : Set (C _⦋0⦌)) (_ : Small.{u} S),
      (∀ x ∈ S, IsSmallKappaCompact.{b,u,u} (SSet.const x) κ) ∧
      ∀ x : C _⦋0⦌,
        ∃ (K : SSet.{b}) (_ : FunctorToTypes.Small.{u} K)
          (d : K ⟶ (fullSubcategory C (fun z ↦ HomotopyCategory.objEquiv z ∈ S)).toSSet)
          (c : simplicialRightCone K ⟶ C),
          simplicialRightConeDiagram.app K ≫ c = d ≫ (fullSubcategory C _).ι ∧
          IsColimitDiagram c ∧
          Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅ HomotopyCategory.mk x)

private theorem small_of_isKappaSmall {K : SSet.{b}} {κ : Cardinal.{u}}
    (h : IsKappaSmall K κ) : FunctorToTypes.Small.{u} K := by
  let : Small.{u} K.N := (show HasCardinalLT K.N κ from h).small
  intro d
  let f : (Σ x : K.N, d.unop ⟶ ⦋x.dim⦌) → K.obj d :=
    fun ⟨x, a⟩ ↦ K.map a.op x.simplex
  apply small_of_surjective (f := f)
  obtain ⟨⟨n⟩⟩ := d
  intro x
  obtain ⟨m, a, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.val y.property, a⟩, hy.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Small colimits in the ambient category provide rank-bounded colimits in
its actual full subcategory of compact objects at every small regular rank. -/
theorem IsIndPresentableQuasicategory.hasColimitsInAllCompactSubcategories
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (h : IsIndPresentableQuasicategory.{u,w} C) : HasColimitsInAllCompactSubcategories.{u,w} C := by
  refine ⟨h.1, fun κ hκ ↦ ⟨fullSubcategory_quasicategory _, hκ, ?_⟩⟩
  intro K hK d
  let Q := smallKappaCompactObjects.{max (u + 1) w,u,u} C κ
  let i := Q.ι
  let : FunctorToTypes.Small.{u} K := small_of_isKappaSmall hK
  obtain ⟨c, hd, hc⟩ := h.2 (d ≫ i)
  have hsmall : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u + 1) w,u,u} C κ := fun _ p ↦ h.2 p
  have hRange : SSet.Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ Q := by
    rw [hd]
    exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
  let q := SSet.Subcomplex.lift c (hc.range_le_smallKappaCompactObjects hκ hsmall hK hRange)
  have hq : q ≫ i = c := SSet.Subcomplex.lift_ι _ _
  have hqD : simplicialRightConeDiagram.app K ≫ q = d := by
    apply (cancel_mono i).1
    rw [Category.assoc, hq, hd]
  let z := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hqD⟩
  use z
  apply (isInfinityColimit_iff_isColimitDiagram d z).2
  rw [Equiv.apply_symm_apply]
  exact IndUniversalProperty.reflectsColimit_fullSubcategory _ q (hq.symm ▸ hc)

/-- Choose the accessibility rank among the ranks in clause (2). -/
theorem HasColimitsInAllCompactSubcategories.hasColimitsInAccessibleCompactSubcategory
    {C : SSet.{max (u + 1) w}} (h : HasColimitsInAllCompactSubcategories.{u,w} C) :
    HasColimitsInAccessibleCompactSubcategory.{u,w} C := by
  obtain ⟨⟨κ, hκ, hacc⟩, hc⟩ := h
  exact ⟨κ, hκ, hacc, hc κ hκ⟩

private def smallModelAmbientIso (D : SSet.{max (u + 1) w}) [FunctorToTypes.Small.{u} D] :
    ambientSource.{u,w} (FunctorToTypes.shrink.{u} D) ≅ D :=
  NatIso.ofComponents (fun d ↦
    (Equiv.ulift.trans (Equiv.ulift.trans (equivShrink (D.obj d)).symm)).toIso) (by
      intro d e a
      ext x
      exact Equiv.symm_apply_apply (equivShrink (D.obj e)) _)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_ambientSmallModel {Q : SSet.{max (u + 1) w}}
    (h : IsEssentiallySmallQuasicategory.{u} Q) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory) (e : ambientSource.{u,w} A ⟶ Q),
      categoricalEquivalences e := by
  obtain ⟨D, hD, hQ, e, he⟩ := h
  let : FunctorToTypes.Small.{u} D := hD
  let A : SSet.{u} := FunctorToTypes.shrink.{u} D
  let i := smallModelAmbientIso D
  have hA : A.Quasicategory := by
    apply (quasicategory_ulift_iff A).1
    apply (quasicategory_ulift_iff _).1
    have : D.Quasicategory := hQ
    have hi : InnerFibration i.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
    exact quasicategory_of_innerFibration i.hom
  exact ⟨A, hA, i.hom ≫ e, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) he⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaClosed_of_ambientSourceEquivalence
    {A : SSet.{u}} [A.Quasicategory] {Q : SSet.{max (u + 1) w}}
    (hQ : IsKappaClosed Q κ) {e : ambientSource.{u,w} A ⟶ Q}
    (he : categoricalEquivalences e) : IsKappaClosed A κ := by
  let : Q.Quasicategory := hQ.quasicategory
  let U := SSet.uliftFunctor.{u+1,u}
  let V := lift.{u+1,w}
  let : (ambientSource.{u,w} A).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff A).2 inferInstance)
  obtain ⟨g, _, _, hg⟩ := categoricalEquivalences.exists_inverse_adjunctions he
  have hLoc : IsLocalizationFunctor g := ⟨e, hg, categoricalEquivalences.fullyFaithful he⟩
  refine ⟨inferInstance, hQ.isRegular, fun {K} hK d ↦ ?_⟩
  have hK₁ := (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff K κ).2 hK
  have hK₂ := (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff (U.obj K) κ).2 hK₁
  obtain ⟨c, hc, hcol⟩ := hLoc.hasColimitsOfShape
    (fun p ↦ hQ.exists_colimitDiagram hK₂ p) (V.map (U.map d))
  let q₁ := descendCone.{u+1,w} c
  let q := descendCone.{u,u+1} q₁
  have hl₁ := liftCone_descendCone.{u+1,w} c
  have hl := liftCone_descendCone.{u,u+1} q₁
  have hcol₁ : IsColimitDiagram q₁ := (isColimitDiagram_liftCone_iff _).1 (hl₁.symm ▸ hcol)
  have hcol₀ : IsColimitDiagram q := (isColimitDiagram_liftCone_iff _).1 (hl.symm ▸ hcol₁)
  have hd : simplicialRightConeDiagram.app K ≫ q = d := by
    apply (fullyFaithfulSSetULift.{u,u+1}).map_injective
    apply (fullyFaithfulSSetULift.{u+1,w}).map_injective
    change V.map (U.map _) = V.map (U.map d)
    rw [← liftCone_diagram.{u,u+1}, hl, ← liftCone_diagram.{u+1,w}, hl₁]
    exact hc
  let z := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hd⟩
  exact ⟨z, (isInfinityColimit_iff_isColimitDiagram d z).2 (by
    rw [Equiv.apply_symm_apply]; exact hcol₀)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Use a small model of the actual compact full subcategory. The Ind
extension has the original Yoneda restriction and the genuine compact
inclusion is its generating restriction. -/
theorem HasColimitsInAccessibleCompactSubcategory.hasKappaClosedIndPresentation
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (h : HasColimitsInAccessibleCompactSubcategory.{u,w} C) : HasKappaClosedIndPresentation.{u,w} C := by
  obtain ⟨κ, hκ, hacc, hclosed⟩ := h
  obtain ⟨hC, hsmall, hgen⟩ := accessible_compactObjects_generate hκ hacc
  let Q := smallKappaCompactObjects.{max (u + 1) w,u,u} C κ
  obtain ⟨A, hA, g, hg⟩ := exists_ambientSmallModel hsmall
  let : A.Quasicategory := hA
  let : (Q : SSet.{max (u + 1) w}).Quasicategory := fullSubcategory_quasicategory _
  let : (ambientInd.{u,u,w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let j := IndAmbient.ambientToRepresentables.{u,u,w} (A := A) hκ
  let : (ambientSource.{u,w} A).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff A).2 inferInstance)
  have hj := IndAmbient.categoricalEquivalences_ambientToRepresentables.{u,u,w} (A := A) hκ
  obtain ⟨k, hjk, hkj⟩ := (categoricalEquivalences_iff_exists_inverse j).1 hj
  have hk := (categoricalEquivalences_iff_exists_inverse k).2 ⟨j, hkj, hjk⟩
  let q := j ≫ k ≫ g
  have hq : categoricalEquivalences q :=
    categoricalEquivalences.comp_mem _ _ hj (categoricalEquivalences.comp_mem _ _ hk hg)
  obtain ⟨F, hF, hKan⟩ := IndAmbient.exists_isPointwiseLeftKan.{u,u,w} (D := C) hκ hC (k ≫ g ≫ Q.ι)
  have hcont : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} F κ :=
    IndAmbient.preservesColimits_of_isPointwiseLeftKan.{u,u,w} (D := C) (f := F) hκ hKan
  have hres : ambientYoneda hκ ≫ F = q ≫ Q.ι := by
    rw [← IndAmbient.ambientToRepresentables_inclusion, Category.assoc, hF]
    simp only [q, Category.assoc]
    rfl
  refine ⟨κ, A, isKappaClosed_of_ambientSourceEquivalence hclosed hg, F, ?_⟩
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (IndAmbient.printedInd_equivalenceCriterion_in_ambient hκ F hC hcont).2.2
  dsimp only
  rw [hres]
  refine ⟨SimplicialMap.IsFullyFaithful.comp_of_quasicategories (categoricalEquivalences.fullyFaithful hq)
    (isFullyFaithful_fullSubcategory_ι _), fun x ↦ ?_, generates_comp_of_categoricalEquivalences hq hgen⟩
  exact (isSmallKappaCompact_const_iff_isKappaCompactVertex _ κ).1
    ((mem_fullSubcategory_obj_zero _ _).1 (q.app (op ⦋0⦌) x).property)

set_option backward.isDefEq.respectTransparency false in
private theorem admitsSmallColimits_lift {B : SSet.{u + 1}} [B.Quasicategory]
    (hB : PresheafAmbient.AdmitsSmallColimits.{u} B) :
    PresheafAmbient.AdmitsSmallColimits.{u} (lift.{u+1,w}.obj B) := by
  intro K hK d
  let : (lift.{u+1,w}.obj B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : FunctorToTypes.Small.{u+1} K := fun n ↦ _root_.small_lift.{_,u+1,u} (K.obj n)
  let J := FunctorToTypes.shrink.{u+1} K
  let e := shrinkLiftIso.{u+1,w} K
  let : FunctorToTypes.Small.{u} J := fun n ↦
    small_of_injective (f := fun x ↦ e.hom.app n (ULift.up x))
      ((e.app n).toEquiv.injective.comp ULift.up_injective)
  let ff := fullyFaithfulSSetULift.{u+1,w}
  let a : J ⟶ B := ff.preimage (e.hom ≫ d)
  have ha : lift.{u+1,w}.map a = e.hom ≫ d := ff.map_preimage _
  obtain ⟨q, hq, hc⟩ := hB a
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ liftCone.{u+1,w} q, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
      ((isColimitDiagram_liftCone_iff q).2 hc)⟩
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
    liftCone_diagram, hq, ha, Functor.id_map, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_comp_of_same_colimit
    {K B C : SSet.{b}} [B.Quasicategory] [C.Quasicategory] (d : K ⟶ B)
    {q r : simplicialRightCone K ⟶ B}
    (hq : simplicialRightConeDiagram.app K ≫ q = d) (hr : simplicialRightConeDiagram.app K ≫ r = d)
    (hqCol : IsColimitDiagram q) (hrCol : IsColimitDiagram r)
    (G : B ⟶ C) (hqG : IsColimitDiagram (q ≫ G)) : IsColimitDiagram (r ≫ G) := by
  let vq := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
  let vr := (simplicialUndercategoryVertexEquiv d).symm ⟨r, hr⟩
  have hv : IsInfinityColimit d vq := by
    simpa only [isInfinityColimit_iff_isColimitDiagram, vq, Equiv.apply_symm_apply] using hqCol
  have hw : IsInfinityColimit d vr := by
    simpa only [isInfinityColimit_iff_isColimitDiagram, vr, Equiv.apply_symm_apply] using hrCol
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  obtain ⟨hvI⟩ := ((isInfinityColimit_iff_isHInitial d vq).1 hv).isInitial_homotopyCategory
  obtain ⟨hwI⟩ := ((isInfinityColimit_iff_isHInitial d vr).1 hw).isInitial_homotopyCategory
  let p := simplicialUndercategoryPostcomp d G
  let e : HomotopyCategory.mk (p.app (op ⦋0⦌) vq) ≅ HomotopyCategory.mk (p.app (op ⦋0⦌) vr) :=
    (SSet.hoFunctor.map p).toFunctor.mapIso (hvI.uniqueUpToIso hwI)
  have hpost (z : (simplicialUndercategory d) _⦋0⦌) :
      SimplicialMap.IsHInitial (p.app (op ⦋0⦌) z) ↔
        IsColimitDiagram ((simplicialUndercategoryVertexEquiv d z).val ≫ G) := by
    rw [← isInfinityColimit_iff_isHInitial (d ≫ G), isInfinityColimit_iff_isColimitDiagram,
      simplicialUndercategoryVertexEquiv_postcomp]
  have hqI := (hpost vq).2 (by simpa only [vq, Equiv.apply_symm_apply] using hqG)
  simpa only [vr, Equiv.apply_symm_apply] using
    (hpost vr).1 ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).1 hqI)

set_option backward.isDefEq.respectTransparency false in
private theorem counitAreHomotopic {B C : SSet.{b}} [B.Quasicategory] [C.Quasicategory]
    {L : B ⟶ C} {G : C ⟶ B} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) : AreHomotopic (G ≫ L) (𝟙 C) := by
  let : C.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  have hEq := η.isEquivalenceCylinder_whisker_opCounit hη hG (𝟙 C)
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp] at hEq
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  have h := functionSpaceIsoClass_eq_of_cylinder η.opCounit.h fun x ↦
    (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).1 hEq x)
  simpa only [η.opCounit.h₀, η.opCounit.h₁] using h

private theorem isColimitDiagram_comp_iff_of_homotopy
    {K B C : SSet.{b}} [C.Quasicategory] {G G' : B ⟶ C}
    (h : AreHomotopic G G') (q : simplicialRightCone K ⟶ B) :
    IsColimitDiagram (q ≫ G) ↔ IsColimitDiagram (q ≫ G') := by
  let p := stdSimplex.isTerminalObj₀.from C
  let : InnerFibration p := (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  have he := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (h.comp_left q)
  exact (isRelativeColimitDiagram_stdSimplexZero_iff (q ≫ G)).symm.trans
    ((isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq p he).trans
      (isRelativeColimitDiagram_stdSimplexZero_iff (q ≫ G')))

set_option backward.isDefEq.respectTransparency false in
/-- For a reflective adjunction with small colimits in its source, continuity
of the right adjoint is exactly continuity of the actual localization endofunctor. -/
theorem IsQuasicategoryLeftAdjoint.preservesSmallKappaFilteredColimits_right_iff
    {B C : SSet.{b}} [B.Quasicategory] [C.Quasicategory]
    {L : B ⟶ C} {G : C ⟶ B} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) (hB : PresheafAmbient.AdmitsSmallColimits.{u} B)
    (κ : Cardinal.{u}) :
    PreservesSmallKappaFilteredColimits.{b,u,u} G κ ↔
      PreservesSmallKappaFilteredColimits.{b,u,u} (L ≫ G) κ := by
  constructor
  · intro h K _ hK c hc
    rw [← Category.assoc]
    exact h hK (c ≫ L) (hAdj.isColimitDiagram_comp c hc)
  · intro h K hsmall hK c hc
    let : FunctorToTypes.Small.{u} K := hsmall
    let i := simplicialRightConeDiagram.app K
    let d := (i ≫ c) ≫ G
    obtain ⟨q, hq, hqCol⟩ := hB (K := K) d
    have hCounit := counitAreHomotopic hAdj hG
    have hc' : IsColimitDiagram (c ≫ G ≫ L) :=
      (isColimitDiagram_comp_iff_of_homotopy hCounit c).2 (by simpa only [Category.comp_id] using hc)
    have hqL : i ≫ (q ≫ L) = d ≫ L := by rw [← Category.assoc, hq]
    have hcL : i ≫ (c ≫ G ≫ L) = d ≫ L := by simp only [d, Category.assoc]
    have hqLG : IsColimitDiagram ((q ≫ L) ≫ G) := by rw [Category.assoc]; exact h hK q hqCol
    have hcG := isColimitDiagram_comp_of_same_colimit (d ≫ L) hqL hcL
      (hAdj.isColimitDiagram_comp q hqCol) hc' G hqLG
    have he := (isColimitDiagram_comp_iff_of_homotopy (hCounit.comp_right G) c).1
    simpa only [Category.assoc, Category.id_comp] using he (by simpa only [Category.assoc] using hcG)

/-- Clause (5) can be stated with continuity of either the right adjoint
or the localization endofunctor. The small regular rank stays the same. -/
theorem hasAccessiblePresheafLocalization_iff_endofunctor
    (C : SSet.{max (u + 1) w}) [C.Quasicategory] :
    HasAccessiblePresheafLocalization.{u,w} C ↔ HasKappaContinuousPresheafLocalization.{u,w} C := by
  have hB (A : SSet.{u}) [A.Quasicategory] :
      PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u,w} A) := by
    let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
    have hc : PresheafAmbient.AdmitsSmallColimits.{u} (printedPresheaves A) :=
      fun d ↦ exists_colimitDiagram_functorSpaces d
    intro K hK d
    exact @admitsSmallColimits_lift.{u,w} (printedPresheaves A) inferInstance hc K hK d
  refine ⟨HasAccessiblePresheafLocalization.hasKappaContinuousPresheafLocalization, ?_⟩
  rintro ⟨A, hA, L, G, hAdj, hG, κ, hκ, h⟩
  let : A.Quasicategory := hA
  exact ⟨A, hA, L, G, hAdj, hG, κ, hκ,
    (hAdj.preservesSmallKappaFilteredColimits_right_iff hG (hB A) κ).2 h⟩

private theorem smallRightMappingSpace_presheaves {A : SSet.{u}}
    (x y : (PresheafAmbient.presheaves.{u,w} A) _⦋0⦌) :
    FunctorToTypes.Small.{u} (rightMappingSpace x y) := by
  obtain ⟨x, rfl⟩ := ULift.up_surjective x
  obtain ⟨y, rfl⟩ := ULift.up_surjective y
  have hShared := small_rightMappingSpace_printedPresheaves x y
  let : FunctorToTypes.Small.{u} (rightMappingSpace x y) := fun d ↦ by
    let := hShared d
    exact small_of_injective (((rightMappingSpaceIso x y).app d).toEquiv.injective)
  let h := IndAmbient.small_lift.{u+1,w,u} (rightMappingSpace x y)
  intro d
  let := h d
  exact small_of_injective (((IndAmbient.liftRightMappingSpaceIso.{u+1,w} x y).app d).symm.toEquiv.injective)

private theorem essentiallySmall_of_fullyFaithful_to_presheaves {A : SSet.{u}}
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (G : C ⟶ PresheafAmbient.presheaves.{u,w} A) (hG : SimplicialMap.IsFullyFaithful G)
    (x y : C _⦋0⦌) : IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  let P := PresheafAmbient.presheaves.{u,w} A
  let x' := G.app (op ⦋0⦌) x
  let y' := G.app (op ⦋0⦌) y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (C := P) x' y').KanComplex := rightMappingSpace_kanComplex _ _
  have hW := (fullyFaithful_iff_geometric G).1 hG x y
  obtain ⟨k, h₁, h₂⟩ := (geometricEquivalence_iff_homotopyInverse _).1 hW
  exact ⟨_, smallRightMappingSpace_presheaves x' y', inferInstance, k,
    (geometricEquivalence_iff_homotopyInverse k).2 ⟨_, h₂, h₁⟩⟩

private theorem isSmallKappaCompact_ambientYonedaVertex {A : SSet.{u}}
    (x : (ambientSource.{u,w} A) _⦋0⦌) (κ : Cardinal.{u}) :
    IsSmallKappaCompact.{max (u + 1) w,u,u}
      (SSet.const ((PresheafAmbient.yoneda.{u,w} A).app (op ⦋0⦌) x)) κ := by
  obtain ⟨a, rfl⟩ := ULift.up_surjective x
  obtain ⟨x, rfl⟩ := ULift.up_surjective a
  apply (isSmallKappaCompact_const_iff_isKappaCompactVertex _ κ).2
  apply (IndAmbient.isKappaCompactVertex_lift_iff κ _).2
  exact (isSmallKappaCompact_const_iff_isKappaCompactVertex _ κ).1
    (isSmallKappaCompact_printedYonedaVertex x κ)

private theorem isKappaCompactObject_iff {C : SSet.{b}} (κ : Cardinal.{u}) (x : C _⦋0⦌) :
    IsKappaCompactObject.{b,u,u} κ x ↔ HasSmallKappaFilteredColimits.{b,u,u} C κ ∧
      IsSmallKappaCompact.{b,u,u} (SSet.const x) κ := by
  unfold IsKappaCompactObject IsSmallKappaCompact
  simp only [liftCorepresentingCone, corepresentingSpaces, SSet.yonedaEquiv_const, compactTestCone]
  rfl

private theorem localizationCounitVertexIso {B C : SSet.{b}} [B.Quasicategory] [C.Quasicategory]
    {L : B ⟶ C} {G : C ⟶ B} (h : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) (x : C _⦋0⦌) :
    Nonempty (HomotopyCategory.mk ((G ≫ L).app (op ⦋0⦌) x) ≅ HomotopyCategory.mk x) := by
  let : C.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.op
  have hEq := η.isEquivalenceCylinder_whisker_opCounit hη hG (𝟙 C)
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp] at hEq
  obtain ⟨δ, hδ⟩ := isIso_atVertex_of_naturallyEquivalent
    (show NaturallyEquivalent (G ≫ L) (𝟙 C) from
      ⟨η.opCounit.h, η.opCounit.h₀, η.opCounit.h₁,
        fun y ↦ (isIso_homMk_iff_nonempty_invStruct _).1
          ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).1 hEq y)⟩)
  have := hδ x
  exact ⟨asIso (HomotopyCategory.homMk (atVertex δ x))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The generators of an accessible presheaf localization are the images
of the original Yoneda vertices. Each colimit presentation comes from the
literal density cone on the presheaf given by the right adjoint. -/
theorem HasAccessiblePresheafLocalization.hasCompactColimitGenerators
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] (h : HasAccessiblePresheafLocalization.{u,w} C) :
    HasCompactColimitGenerators.{u,max (u + 1) w} C := by
  obtain ⟨A, hA, L, G, hAdj, hG, κ, hκ, hCont⟩ := h
  let : A.Quasicategory := hA
  let A' := ambientSource.{u,w} A
  let B := PresheafAmbient.presheaves.{u,w} A
  let j := PresheafAmbient.yoneda.{u,w} A
  let T := j ≫ L
  let S := Set.range (T.app (op ⦋0⦌))
  let P : ObjectProperty C.HomotopyCategory := fun z ↦ HomotopyCategory.objEquiv z ∈ S
  let Q := fullSubcategory C P
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hB : PresheafAmbient.AdmitsSmallColimits.{u} B :=
    admitsSmallColimits_lift (B := printedPresheaves A) (fun d ↦ exists_colimitDiagram_functorSpaces d)
  have hC : PresheafAmbient.AdmitsSmallColimits.{u} C :=
    fun d ↦ (show IsLocalizationFunctor L from ⟨G, hAdj, hG⟩).hasColimitsOfShape (fun d ↦ hB d) d
  let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u+1,u}).obj A) :=
    IndAmbient.small_lift.{u,u+1,u} A
  let : FunctorToTypes.Small.{u} A' :=
    IndAmbient.small_lift.{u+1,w,u} ((SSet.uliftFunctor.{u+1,u}).obj A)
  have hs : Small.{u} S := small_range (T.app (op ⦋0⦌))
  have hSmallCont : IsSmallKappaContinuous.{max (u + 1) w,u,u} G κ :=
    ⟨⟨inferInstance, hκ, fun _ d ↦ hC d⟩, inferInstance, hCont⟩
  refine ⟨essentiallySmall_of_fullyFaithful_to_presheaves G hG, hC,
    κ, hκ, S, hs, ?_, ?_⟩
  · rintro x ⟨a, rfl⟩
    have hs : IsKappaCompactObject.{max (u+1) w,u,u} κ (j.app (op ⦋0⦌) a) :=
      (isKappaCompactObject_iff κ _).2
        ⟨⟨inferInstance, hκ, fun _ d ↦ hB d⟩, isSmallKappaCompact_ambientYonedaVertex a κ⟩
    have hi := IsQuasicategoryLeftAdjoint.isKappaCompactObject_image.{max (u+1) w,u,u}
      (F := L) (G := G) hAdj hSmallCont hs
    change IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const (L.app (op ⦋0⦌) (j.app (op ⦋0⦌) a))) κ
    exact ((isKappaCompactObject_iff κ _).1 hi).2
  · intro x
    let X := G.app (op ⦋0⦌) x
    let K := PresheafAmbient.densityIndex A X
    let c : simplicialRightCone K ⟶ B := PresheafAmbient.densityCone A X
    let p := PointwiseKanExtension.linkProjection j (SSet.const X : Δ[0] ⟶ B)
    have hc := PresheafAmbient.isColimitDiagram_densityCone A X
    have hbase : simplicialRightConeDiagram.app K ≫ (c ≫ L) = p ≫ T := by
      have h₀ : simplicialRightConeDiagram.app K ≫ c = p ≫ j :=
        PointwiseKanExtension.linkEvaluation_inl ..
      rw [← Category.assoc, h₀, Category.assoc]
    let d := SSet.Subcomplex.lift (p ≫ T)
      (range_le_fullSubcategory_of_vertices P _ fun k ↦ ⟨p.app (op ⦋0⦌) k, rfl⟩)
    refine ⟨K, PresheafAmbient.densityIndex_small A X, d, c ≫ L,
      hbase.trans (SSet.Subcomplex.lift_ι _ _).symm, hAdj.isColimitDiagram_comp c hc, ?_⟩
    have hApex : colimitConeApex (c ≫ L) = (G ≫ L).app (op ⦋0⦌) x := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c ≫ L) = _
      have h₁ : simplicialRightConePoint.app K ≫ c = SSet.const X :=
        PointwiseKanExtension.linkEvaluation_inr ..
      rw [← Category.assoc, h₁, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    rw [hApex]
    exact localizationCounitVertexIso hAdj hG x

/-- Lift the vertices, edges and compositional triangles of the original
homotopy category to the common ambient simplicial universe. -/
private def liftHomotopyCategory (B : SSet.{u+1}) :
    B.HomotopyCategory ⥤ (lift.{u+1,w}.obj B).HomotopyCategory := by
  let E {x y : B _⦋0⦌}
      (e : ((SSet.truncation 2).obj B).Edge x y) :
      ((SSet.truncation 2).obj (lift.{u+1,w}.obj B)).Edge (ULift.up x) (ULift.up y) :=
    ⟨ULift.up e.edge, congrArg ULift.up e.src_eq, congrArg ULift.up e.tgt_eq⟩
  refine SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj B)
    (fun x ↦ HomotopyCategory.mk (X := lift.{u+1,w}.obj B) (ULift.up x))
    (fun e ↦ SSet.Truncated.HomotopyCategory.homMk (E e)) ?_ ?_
  · intro x
    exact SSet.Truncated.HomotopyCategory.homMk_id
      (V := (SSet.truncation 2).obj (lift.{u+1,w}.obj B)) (ULift.up x)
  · intro x y z h k l hComp
    exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk
      (SSet.Truncated.Edge.CompStruct.mk (e₀₁ := E h) (e₁₂ := E k) (e₀₂ := E l)
        (ULift.up hComp.simplex) (congrArg ULift.up hComp.d₂)
        (congrArg ULift.up hComp.d₀) (congrArg ULift.up hComp.d₁))

private theorem colimitConeApex_comp
    {K B C : SSet.{b}} (c : simplicialRightCone K ⟶ B) (L : B ⟶ C) :
    colimitConeApex (c ≫ L) = L.app (op ⦋0⦌) (colimitConeApex c) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c ≫ L) = _
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

private theorem colimitConeApex_lift {K B : SSet.{u+1}} (q : simplicialRightCone K ⟶ B) :
    colimitConeApex (liftCone.{u+1,w} q) = ULift.up (colimitConeApex q) := by
  change SSet.yonedaEquiv (simplicialJoinInr (lift.{u+1,w}.obj K) Δ[0] ≫ liftCone.{u+1,w} q) = _
  rw [liftCone_point.{u+1,w}]
  have h : simplicialJoinInr K Δ[0] ≫ q = SSet.const (colimitConeApex q) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [h, lift_const]
  exact SSet.yonedaEquiv_const _

set_option backward.isDefEq.respectTransparency false in
private theorem exists_smallColimitPreservingExtension {A : SSet.{u}}
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (t : ambientSource.{u,w} A ⟶ C) :
    ∃ L : PresheafAmbient.presheaves.{u,w} A ⟶ C,
      PresheafAmbient.PreservesSmallColimits.{u} L ∧
        AreHomotopic (PresheafAmbient.yoneda.{u,w} A ≫ L) t := by
  let B := PresheafAmbient.presheaves.{u,w} A
  let j := PresheafAmbient.yoneda.{u,w} A
  let V := PresheafAmbient.colimitPreservingFunctors.{u,w} A C
  let R := PresheafAmbient.yonedaRestriction.{u,w} A C
  let : (V : SSet.{max (u+1) w}).Quasicategory := by
    unfold V PresheafAmbient.colimitPreservingFunctors
    exact fullSubcategory_quasicategory _
  have hR : SimplicialMap.IsCategoricalEquivalence R :=
    .of_categoricalEquivalences R (PresheafAmbient.categoricalEquivalences_yonedaRestriction A hC)
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff R).1 hR).2
  let t₀ := functionSpaceVertexEquiv _ _ t
  obtain ⟨x, ⟨e⟩⟩ := (essImage_vertex R t₀).1
    (hEss.mem_essImage (HomotopyCategory.mk t₀))
  let L := (functionSpaceVertexEquiv B C).symm x.val
  have hp : PresheafAmbient.PreservesSmallColimits.{u} L := by
    have hx := x.property
    change x.val ∈ (fullSubcategory ((ihom B).obj C) (fun y ↦
      PresheafAmbient.PreservesSmallColimits.{u}
        ((functionSpaceVertexEquiv B C).symm (HomotopyCategory.objEquiv y)))).obj _ at hx
    have hL : PresheafAmbient.PreservesSmallColimits.{u} L :=
      (mem_fullSubcategory_obj_zero _ _).1 hx
    exact @hL
  refine ⟨L, hp, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ?_⟩
  have he : functionSpaceVertexEquiv _ _ (j ≫ L) = R.app (op ⦋0⦌) x := by
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    rfl
  exact Quotient.sound ⟨eqToIso (congrArg HomotopyCategory.mk he) ≪≫ e⟩

set_option backward.isDefEq.respectTransparency false in
private theorem compactImages_of_presheafExtension {A : SSet.{u}} [A.Quasicategory]
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} C κ)
    {L : PresheafAmbient.presheaves.{u,w} A ⟶ C} (hL : PresheafAmbient.PreservesSmallColimits.{u} L)
    (hgen : ∀ a : (ambientSource.{u,w} A) _⦋0⦌, IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const ((PresheafAmbient.yoneda.{u,w} A ≫ L).app (op ⦋0⦌) a)) κ)
    {x : (printedPresheaves A) _⦋0⦌} (hx : IsSmallKappaCompact.{u+1,u,u} (SSet.const x) κ) :
    IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const (L.app (op ⦋0⦌) (ULift.up x))) κ := by
  obtain ⟨K, p, q, hK, hq, hbase, ⟨r⟩⟩ :=
    (isSmallKappaCompact_printedPresheaf_iff_exists_small_diagram A x hκ).1 hx
  let B := printedPresheaves A
  let U := SSet.uliftFunctor.{u+1,u}
  let V := lift.{u+1,w}
  let J := V.obj (U.obj K)
  let c := liftCone.{u+1,w} q ≫ L
  let : FunctorToTypes.Small.{u} (U.obj K) := IndAmbient.small_lift.{u,u+1,u} K
  let : FunctorToTypes.Small.{u} J := IndAmbient.small_lift.{u+1,w,u} (U.obj K)
  have hJ₁ := (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff K κ).2 hK
  have hJ : IsKappaSmall J κ :=
    (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff (U.obj K) κ).2 hJ₁
  have hc : IsColimitDiagram c := hL (liftCone q) ((isColimitDiagram_liftCone_iff q).2 hq)
  have hcD : simplicialRightConeDiagram.app J ≫ c =
      V.map (U.map p) ≫ PresheafAmbient.yoneda.{u,w} A ≫ L := by
    change simplicialRightConeDiagram.app J ≫ liftCone.{u+1,w} q ≫ L = _
    rw [← Category.assoc, liftCone_diagram, hbase, Functor.map_comp, Category.assoc]
  have hApex : colimitConeApex c = L.app (op ⦋0⦌) (ULift.up (colimitConeApex q)) :=
    (colimitConeApex_comp (liftCone q) L).trans (congrArg (L.app (op ⦋0⦌)) (colimitConeApex_lift q))
  have r' := r.map (liftHomotopyCategory.{u,w} B ⋙ mapHomotopyCategory L)
  change Retract (HomotopyCategory.mk (L.app (op ⦋0⦌) (ULift.up x)))
    (HomotopyCategory.mk (L.app (op ⦋0⦌) (ULift.up (colimitConeApex q)))) at r'
  apply isSmallKappaCompact_of_retract (hApex.symm ▸ r')
  have h : IsSmallKappaCompact.{max (u+1) w,u,u} (simplicialRightConePoint.app J ≫ c) κ := by
    apply isSmallKappaCompact_colimitConePoint hκ hC hJ c hc
    intro a
    rw [hcD]
    have hs : (SSet.const a : (Δ[0] : SSet.{max (u+1) w}) ⟶ J) ≫
        V.map (U.map p) ≫ PresheafAmbient.yoneda.{u,w} A ≫ L =
        SSet.const ((PresheafAmbient.yoneda.{u,w} A ≫ L).app (op ⦋0⦌)
          ((V.map (U.map p)).app (op ⦋0⦌) a)) := by
      rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
    rw [hs]
    exact @hgen _
  have hpoint : simplicialRightConePoint.app J ≫ c = SSet.const (colimitConeApex c) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [← hpoint]
  exact @h

set_option backward.isDefEq.respectTransparency false in
/-- Close the given small generator set under small-rank colimits by using
the compact presheaves on a small model of its full subcategory. Their
images under the colimit extension form an essentially small compact
generator for filtered colimits at the same rank. -/
theorem HasCompactColimitGenerators.isPresentableQuasicategory
    {C : SSet.{max (u+1) w}} [C.Quasicategory]
    (h : HasCompactColimitGenerators.{u,max (u+1) w} C) : IsIndPresentableQuasicategory.{u,w} C := by
  obtain ⟨hLocal, hC, κ, hκ, S, hS, hsCompact, hsGen⟩ := h
  let P : ObjectProperty C.HomotopyCategory := fun z ↦ HomotopyCategory.objEquiv z ∈ S
  let Q := fullSubcategory C P
  have hsmall : IsEssentiallySmallQuasicategory.{u} Q.toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hLocal S hS
  obtain ⟨A, hA, e, he⟩ := exists_ambientSmallModel hsmall
  let : A.Quasicategory := hA
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let j := PresheafAmbient.yoneda.{u,w} A
  let : (ambientSource.{u,w} A).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff A).2 hA)
  let : Q.toSSet.Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨g, _, hge⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  obtain ⟨L, hL, hRes⟩ := exists_smallColimitPreservingExtension hC (e ≫ Q.ι)
  have hLgen (a : (ambientSource.{u,w} A) _⦋0⦌) :
      IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const ((j ≫ L).app (op ⦋0⦌) a)) κ := by
    obtain ⟨H, h₀, h₁, hH⟩ := exists_equivalenceCylinder_of_homotopic hRes
    obtain ⟨η, hη⟩ := isIso_atVertex_of_naturallyEquivalent
      (show NaturallyEquivalent (j ≫ L) (e ≫ Q.ι) from ⟨H, h₀, h₁, fun x ↦
        (isIso_homMk_iff_nonempty_invStruct _).1
          ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).1 hH x)⟩)
    have := hη a
    apply isSmallKappaCompact_of_retract (Retract.ofIso (asIso (HomotopyCategory.homMk (atVertex η a))))
    exact hsCompact _ ((mem_fullSubcategory_obj_zero P _).1 (e.app (op ⦋0⦌) a).property)
  have hLsurj (x : C _⦋0⦌) : ∃ X : (printedPresheaves A) _⦋0⦌,
      Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) (ULift.up X)) ≅ HomotopyCategory.mk x) := by
    obtain ⟨K, hK, d, c, hcd, hc, ⟨hx⟩⟩ := hsGen x
    let : FunctorToTypes.Small.{u} K := hK
    have hB : PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u,w} A) :=
      admitsSmallColimits_lift.{u,w} (B := printedPresheaves A)
      (fun d ↦ exists_colimitDiagram_functorSpaces d)
    obtain ⟨q, hq, hqcol⟩ := hB (d ≫ g ≫ j)
    have hBase : AreHomotopic (simplicialRightConeDiagram.app K ≫ (q ≫ L))
        (simplicialRightConeDiagram.app K ≫ c) := by
      rw [← Category.assoc, hq, hcd]
      have hg : AreHomotopic (g ≫ e) (𝟙 Q.toSSet) :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hge
      have h₁ := hRes.comp_left (d ≫ g)
      have h₂ := (hg.comp_left d).comp_right Q.ι
      rw [Category.assoc, Category.comp_id, Category.assoc] at h₂
      change AreHomotopic ((d ≫ g ≫ j) ≫ L) (d ≫ Q.ι)
      rw [Category.assoc, Category.assoc]
      rw [Category.assoc] at h₁
      exact h₁.trans h₂
    obtain ⟨iso⟩ := colimitApex_iso_of_baseHomotopy (q ≫ L) c (hL q hqcol) hc hBase
    obtain ⟨X, hX⟩ := ULift.up_surjective (colimitConeApex q)
    rw [colimitConeApex_comp, ← hX] at iso
    exact ⟨X, ⟨iso ≪≫ hx⟩⟩
  have hCκ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} C κ := fun _ d ↦ hC d
  obtain ⟨I, V, hV, hAll⟩ := exists_small_compactPrintedPresheaf_representatives A hκ
  let T := Set.range (fun i : I ↦ L.app (op ⦋0⦌) (ULift.up (V i)))
  let R : ObjectProperty C.HomotopyCategory := fun z ↦ HomotopyCategory.objEquiv z ∈ T
  have hR : IsEssentiallySmallQuasicategory.{u} (fullSubcategory C R).toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hLocal T (small_range _)
  have hRc (x : (fullSubcategory C R).toSSet _⦋0⦌) :
      IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const x.val) κ := by
    obtain ⟨i, hi⟩ := (mem_fullSubcategory_obj_zero R _).1 x.property
    change L.app (op ⦋0⦌) (ULift.up (V i)) = x.val at hi
    rw [← hi]
    exact compactImages_of_presheafExtension hκ hCκ hL hLgen (hV i)
  refine ⟨⟨κ, hκ, ?_⟩, hC⟩
  apply accessible_of_essentiallySmall_compact_generator hκ hCκ R hR hRc
  intro M hreplete hclosed hbase x
  obtain ⟨X, hX⟩ := hLsurj x
  apply hreplete hX
  obtain ⟨E, d, hsmallN, hN, _, hc, hx, hbaseD, _⟩ := exists_printedCompactPresheaf_presentation A X hκ
  let F := smallSimplicialSubsetDiagram (printedYonedaDensityIndex A X) κ
  let N := nerve (SmallSimplicialSubsets (printedYonedaDensityIndex A X) κ)
  let c : simplicialRightCone N ⟶ printedPresheaves A :=
    simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ E
  let : FunctorToTypes.Small.{u} N := hsmallN
  let : FunctorToTypes.Small.{u} (lift.{u+1,w}.obj N) := IndAmbient.small_lift N
  let q := liftCone.{u+1,w} c ≫ L
  have hN' : IsKappaFiltered (lift.{u+1,w}.obj N) κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff _ _).2
        ((isKappaFiltered_iff_shared _ _).1 hN))
  have hApex : colimitConeApex q = L.app (op ⦋0⦌) (ULift.up X) := by
    have hx' : colimitConeApex c = X :=
      (congrArg SSet.yonedaEquiv hx).trans (SSet.yonedaEquiv_const X)
    rw [colimitConeApex_comp, colimitConeApex_lift, hx']
  rw [← hApex]
  apply hclosed hN' q (hL _ ((isColimitDiagram_liftCone_iff c).2 hc))
  intro a
  obtain ⟨a, rfl⟩ := ULift.up_surjective a
  have hdiagram : simplicialRightConeDiagram.app (lift.{u+1,w}.obj N) ≫ q =
      lift.{u+1,w}.map (d ≫ (printedCompactPresheaves A κ).ι) ≫ L := by
    change simplicialRightConeDiagram.app _ ≫ liftCone.{u+1,w} c ≫ L = _
    rw [← Category.assoc, liftCone_diagram, hbaseD]
  rw [hdiagram]
  let z := d.app (op ⦋0⦌) a
  obtain ⟨i, ⟨iso⟩⟩ := hAll z.val ((mem_printedCompactPresheaves_vertex A κ _).1 z.property)
  let y : (fullSubcategory C R).toSSet _⦋0⦌ :=
    ⟨L.app (op ⦋0⦌) (ULift.up (V i)), (mem_fullSubcategory_obj_zero R _).2 ⟨i, rfl⟩⟩
  have hi := (liftHomotopyCategory.{u,w} (printedPresheaves A) ⋙ mapHomotopyCategory L).mapIso iso
  exact hreplete ⟨hi⟩ (hbase y)

/-- **HTT Theorem 5.5.1.1 (Simpson).** The six printed conditions are
equivalent for the original quasicategory. The small generator universe,
rank universe and presheaf value universe are fixed when the ambient
universe of the original category is enlarged. -/
theorem simpsonPresentability_tfae (C : SSet.{max (u+1) w}) [C.Quasicategory] :
    List.TFAE [
      IsIndPresentableQuasicategory.{u,w} C,
      HasColimitsInAllCompactSubcategories.{u,w} C,
      HasColimitsInAccessibleCompactSubcategory.{u,w} C,
      HasKappaClosedIndPresentation.{u,w} C,
      HasKappaContinuousPresheafLocalization.{u,w} C,
      HasCompactColimitGenerators.{u,max (u+1) w} C] := by
  tfae_have 1 → 2 := IsIndPresentableQuasicategory.hasColimitsInAllCompactSubcategories
  tfae_have 2 → 3 := HasColimitsInAllCompactSubcategories.hasColimitsInAccessibleCompactSubcategory
  tfae_have 3 → 4 := HasColimitsInAccessibleCompactSubcategory.hasKappaClosedIndPresentation
  tfae_have 4 → 5 := fun h ↦
    h.hasAccessiblePresheafLocalization.hasKappaContinuousPresheafLocalization
  tfae_have 5 → 6 := fun h ↦
    ((hasAccessiblePresheafLocalization_iff_endofunctor C).2 h).hasCompactColimitGenerators
  tfae_have 6 → 1 := HasCompactColimitGenerators.isPresentableQuasicategory
  tfae_finish

end

end HigherToposTheory
