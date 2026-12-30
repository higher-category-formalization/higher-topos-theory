module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FaceClass
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.OneFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SectionSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter5.PresentableCategoriesDuality
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors
import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
import HigherToposTheory.Chapter6.LTopEtaleDuality
import HigherToposTheory.Chapter6.LTopRTopDuality

/-!
HTT Theorem 6.3.5.13 (b″), p. 625. The Cartesian fibration classified by
the inverse images is also coCartesian. We use the edge criterion of
Corollary 5.2.2.5, which applies Corollary 5.2.2.4 cited on p. 625.
The terminal shift follows Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open BicartesianDualClassification ProperGeometricMorphisms EtaleSliceFibration

/-- Each actual transition of the classifier is an étale inverse image.
Transport its left adjoint to the strict fibres of the given fibration. -/
private theorem bicartesianOfInverseImages
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base)
    (hclass : IsCartesianClassifiedBy q (inverseImages X)) :
    IsBicartesianFibration q := by
  let χ := opFunctor.map X ≫ rTopEtOpToLTopEt ≫ lTopEt.ι ≫ LTop.ι
  have w : oppositeOfClassifier χ = inverseImages X := by
    unfold χ oppositeOfClassifier inverseImages
    rw [← Category.assoc rTopEtOpToLTopEt, rTopEtOpToLTopEt_comp_ι]
    rfl
  have hc : ClassifiesLargeCartesianFibration q (oppositeOfClassifier χ) :=
    w.symm ▸ hclass.classifiesLargeCartesianFibration
  refine ⟨hc.1, hc.1.isCocartesianFibration_iff_forall_associatedRight_hasLeftAdjoint.2 ?_⟩
  intro e g hg
  let l := opEdgeMap e ≫ opFunctor.map X ≫ rTopEtOpToLTopEt
  let a := SSet.yonedaEquiv (l ≫ lTopEt.ι)
  have ha : a ∈ lTopEt.obj (op ⦋1⦌) := (SSet.yonedaEquiv l).property
  have hf := (edge_mem_lTopEt_iff (Edge.mk' a)).1 ha
  rw [edgeInverseImage_mk'] at hf
  let b := SSet.yonedaEquiv (opEdgeMap e ≫ χ)
  let F := catInfinityOneSimplexFunctor b
  have hw : opEdgeMap e ≫ χ = catInfinityEdgeOf F := by
    change opEdgeMap e ≫ χ = ((catInfinity.edgeEquiv _ _).symm
      (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex b))).val
    rw [Equiv.symm_apply_apply]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  obtain ⟨φ, hφ, hEt⟩ := hf
  have hF : IsEtaleInverseImage F := by
    change IsEtaleInverseImage (catInfinityOneSimplexFunctor a.1)
    rw [← hφ]
    exact hEt
  let : InnerFibration q := hc.1.innerFibration
  let (i : Fin 2) : (pullback q (edgeEndpointPoint e i)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q _)
  let C (i : Fin 2) := catInfinity.vertexEquiv (catInfinity.δ i b)
  let (i : Fin 2) : (C i).1.Quasicategory := (C i).2
  let (i : Fin 2) : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (C i).1).Quasicategory :=
    (quasicategory_ulift_iff _).2 (C i).2
  exact exists_leftAdjoint_of_areEquivalent (hc.areEquivalentFunctors_edge e hg hw)
    ((exists_leftAdjoint_ulift_iff F).2 hF.exists_leftAdjoint)

open PointwiseKanExtension ShiftSlice

/-- Apply the shifted face comparison to the original classifier, retaining
the chosen final section and the two equations over the base. -/
private theorem shiftedFaceClassOfInverseImages
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base)
    (one : {s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections q : SSet.{u + 2}) s})
    (hpoint : ∀ j : Δ[0] ⟶ Base, ∃ y : (pullback q j) _⦋0⦌, IsFinal _ y ∧
      (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q j = j ≫ sectionMap q one.val)
    (hBC : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Base,
      IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
        BaseChange q e)
    (hclass : IsCartesianClassifiedBy q (inverseImages X)) :
    ∃ (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
      (U : (cartesianSections q : SSet.{u + 2}) _⦋0⦌)
      (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U),
      let s := lifted q β h
      let f := zeroForget q baseCylinder s shift zeroBase
      let r := oneProjection q baseCylinder s
      let hq := hclass.classifiesLargeCartesianFibration.1
      let cmp := cartesianSectionOneFaceComparison q hq β h U hU
      Vertical q β ∧ IsCocartesianFibration (sliceMap q β h) ∧
      f ≫ pullback.snd q shift = zeroProjection q baseCylinder s ∧
      f ≫ pullback.fst q shift =
        pullback.fst (sliceMap q β h) SSet.ι₀ ≫ ShiftSlice.forget q baseCylinder s ≫
          pullback.fst q baseCylinder ∧
      categoricalEquivalences f ∧
      IsBicartesianFibration r ∧
      categoricalEquivalences cmp ∧
      cmp ≫ cartesianSectionsOneForget q hq β h U hU =
        simplicialOvercategoryProjection (SSet.const U) ∧
      (∀ j, cmp ≫ cartesianSectionsEvaluation r j ≫
          oneForgetAt q baseCylinder s oneBase (SSet.const j) =
        simplicialOvercategoryProjection (SSet.const U) ≫ cartesianSectionsEvaluation q j) ∧
      ∀ χ : Base.{u + 2} ⊗ Δ[1] ⟶ catInfinity.{u + 1},
        ClassifiesLargeCocartesianFibration (sliceMap q β h) χ →
        AreHomotopic (SSet.ι₀ ≫ χ) (SSet.ι₁ ≫ χ) ∧
        CartesianFibrationsEquivalent r (pullback.snd q shift) ∧
        ClassifiesLargeCartesianFibration r (shift ≫ inverseImages X) := by
  exact shiftedFaceClass X hX q (bicartesianOfInverseImages X q hclass) one hpoint hBC hclass

end HigherToposTheory.ShiftSection
