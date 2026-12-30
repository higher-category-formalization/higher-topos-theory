module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.PointedUniversalCircle
public import HigherToposTheory.Chapter7.RelativeBandFunctor.UniversalGerbe
import all HigherToposTheory.Chapter7.RelativeBandFunctor.UniversalGerbe

import HigherToposTheory.Chapter7.RelativeBandFunctor.CircleMarkingDetection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.MarkedGerbeResolution
import all HigherToposTheory.Chapter6.MonomorphismImages
import all HigherToposTheory.Chapter2.RelativeCones

import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMappingDescent
import HigherToposTheory.Chapter7.RelativeBandFunctor.UnbandedGerbeResolution
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
import HigherToposTheory.Chapter5.RightFibrationPresheaves

/-! # Čech descent for genuine degree-one bandings

The full subcategory is needed only after the raw circle marking is
recovered from the degree-zero cone leg. Its inclusion reflects colimits.
-/
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open HigherToposTheory.LowDegreeNonabelianCohomologyDim

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeFixedBandBridge
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  {A : X _⦋0⦌} (hA : IsTruncatedObject 0 A)

set_option backward.isDefEq.respectTransparency false

include hA in
private theorem detectsMark_relativeCircleMarkingClassifier
    {x y : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (a : Edge x y)
    (ha : IsEffectiveEpimorphism (a.map (unbandedGerbesTarget X 1))) :
    DetectsMark (HomotopyCategory.mk A) (a.map (relativeCircleMarkingClassifier hX)) :=
  injective_relativeCircleMarkingClassifier hX a ha hA

include hA in
private theorem isSimplicialResolution_relativeCircleMarks
    (W : AugmentedSimplicialObjectIn (relativeCircleMarks hX (HomotopyCategory.mk A)))
    {x y : X _⦋0⦌} {e : Edge x y}
    (hW : IsCechNerveOf (W ≫ bandedGerbesTarget 1
      (relativeCircleMarkingClassifier hX) (Over.forget (HomotopyCategory.mk A))) e)
    (he : IsEffectiveEpimorphism e)
    (hu : IsSimplicialResolution (W ≫ pullback.fst (relativeCircleMarkingClassifier hX)
      (nerveMap (Over.forget (HomotopyCategory.mk A))))) :
    IsSimplicialResolution W := by
  let χ := relativeCircleMarkingClassifier hX
  let c := HomotopyCategory.mk A
  let U := pullback.fst χ (nerveMap (Over.forget c))
  let p := unbandedGerbesTarget X 1
  let q := augmentedSimplicialObjectConeEquiv _ W
  let k := CechTruncation.degreeVertex.{u + 1} 0
  have hp : IsRightFibration (nerveMap (Over.forget c)) :=
    (fiberedInGroupoids_iff_isRightFibration_nerveMap _).1 (fiberedInGroupoids_over_forget c)
  apply colimit_fixed_marks χ hp q k
  · change IsColimitDiagram (q ≫ U)
    rw [show q ≫ U = augmentedSimplicialObjectConeEquiv _ (W ≫ U) by
      simp only [q, augmentedSimplicialObjectConeEquiv_apply, Category.assoc]]
    exact hu
  · apply detectsMark_relativeCircleMarkingClassifier hX hA ((rightConeEdge k).map (q ≫ U))
    obtain ⟨V, hV, hr⟩ := he
    refine ⟨V, ⟨hV.1, hV.2.trans ?_⟩, hr⟩
    rw [← colimitConeLeg_degreeVertex_zero hW]
    have hq : augmentedSimplicialObjectConeEquiv _ (W ≫ bandedGerbesTarget 1 χ
        (Over.forget c)) = (q ≫ U) ≫ p := by
      simp only [q, augmentedSimplicialObjectConeEquiv_apply, Category.assoc]
      rfl
    rw [hq]
    rfl

private theorem circleMappingSpaceOfSection {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {a : X _⦋0⦌} (ha : IsTruncatedObject 0 a)
    (P : ObjectProperty (relativeCircleMarks hX (HomotopyCategory.mk a)).HomotopyCategory) :
    let c := HomotopyCategory.mk a
    let χ := relativeCircleMarkingClassifier hX
    let U := pullback.fst χ (nerveMap (Over.forget c))
    let F := fullSubcategory (bandedGerbesPullback 1 χ (Over.forget c)) P
    let j := F.ι
    let p := (j ≫ U) ≫ unbandedGerbesTarget X 1
    IsRightFibration p → ∀ f g : (F : SSet.{u + 1}) _⦋0⦌,
    (∀ z : (F : SSet.{u + 1}) _⦋0⦌,
      Nonempty (Edge (overcategoryVertex (Edge.id (p.app (op ⦋0⦌) z)))
        (unbandedGerbeSliceVertex ((j ≫ U).app (op ⦋0⦌) z))) →
      IsWeaklyContractible (leftMappingSpace z g)) →
    IsWeaklyContractible (leftMappingSpace f g) := by
  intro c χ U F j p hp f g hpoint
  let e := overVertexEdgeStruct (p.app (op ⦋0⦌) f)
    (unbandedGerbeSliceVertex ((j ≫ U).app (op ⦋0⦌) f))
  let := hp.innerFibration
  let := quasicategory_of_innerFibration p
  have hv : IsGerbe 1 (overcategoryVertex e) := by
    unfold e
    rw [overcategoryVertex_overVertexEdgeStruct]
    exact isGerbe_unbandedGerbeSliceVertex hX _
  have he := (isNConnective_coe_iff e 1).1 ((isGerbe_overcategoryVertex_iff hX e 1).1 hv).2
  refine mappingSpace_of_cechLift hp f g e he.1 ?_ ?_
  · intro W _ hcech hr
    have hu : IsSimplicialResolution ((W ≫ j) ≫ U) := by
      apply isSimplicialResolution_unbandedGerbes hX
      simpa only [p, Category.assoc] using hr
    have hraw := isSimplicialResolution_relativeCircleMarks hX ha (W ≫ j)
      (e := e) (by simpa only [p, bandedGerbesTarget, Category.assoc] using hcech) he.1 hu
    unfold IsSimplicialResolution at hraw ⊢
    rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc] at hraw
    rw [augmentedSimplicialObjectConeEquiv_apply]
    exact isColimitDiagram_of_fullSubcategory P _ hraw
  · intro w b hb z a
    exact hpoint z (section_of_factorization hX (b.map (j ≫ U)) (a.map (j ≫ U)) hb)


open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeCompatibility
open HomotopicalAlgebra MorphismProperty

/-- HTT Theorem 7.2.2.26 for n = 1. The universal object belongs to the
full subcategory of genuine circle bandings and lies over K(A, 2). -/
public theorem representable_circleBandedGerbesTarget {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (A : CommGrp (discreteObjectsCategory X)) :
    let c := HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val
    let χ := relativeCircleMarkingClassifier hX
    let p := circleBandedGerbesTarget hX A
    let E := (circleBandedGerbes hX A : SSet.{u + 1})
    let K := abelianEMTarget hX 2 A
    ∃ v : E _⦋0⦌, p.app (op ⦋0⦌) v = K ∧
      (bandedGerbesIncl 1 χ (Over.forget c)).app (op ⦋0⦌) v.val = (abelianEMObject hX 2 A).val ∧
      let a := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ E)
      let b := (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
      IsFinal _ v ∧ IsRepresentableRightFibration p ∧
      trivialKanFibrations (simplicialOvercategoryProjection a) ∧
      ∃ q : simplicialOvercategory a ⟶ simplicialOvercategory b,
        trivialKanFibrations q ∧ q ≫ simplicialOvercategoryProjection b =
          simplicialOvercategoryProjection a ≫ p := by
  intro c χ p E K
  obtain ⟨v, hv, ha, hpoint⟩ := exists_pointedUniversalCircle hX A
  refine ⟨v, hv, ha, ?_⟩
  have hp : IsRightFibration p := isRightFibration_circleBandedGerbesTarget hX A
  apply sliceComparisonOfContractibleMaps p hp v K hv
  intro f
  let B := HomotopyCategory.objEquiv A.X
  let := grpObjOfDiscreteIso hX B A.toGrp (Iso.refl _)
  let U := pullback.fst χ (nerveMap (Over.forget c))
  let P := fun z : (relativeCircleMarks hX c).HomotopyCategory ↦
    IsCircleBanding hX B (U.app (op ⦋0⦌) (HomotopyCategory.objEquiv z))
      (relativeCircleMarkOfVertex hX c (HomotopyCategory.objEquiv z))
  have hB : IsTruncatedObject 0 B.val := (mem_fullSubcategory_obj_zero _ _).1 B.property
  exact circleMappingSpaceOfSection hX hB P hp f v hpoint

end HigherToposTheory.RelativeBandFunctor
