module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ZeroFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftDiagram
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.OneFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SectionSlice
import all HigherToposTheory.Chapter5.CompactlyGeneratedDuality
import HigherToposTheory.Chapter5.BicartesianClassificationDuality
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit

/-!
HTT 6.3.5.13 (b″), p. 625. The Cartesian classifier on the one-face.
For the shift see Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms ShiftSlice

set_option backward.isDefEq.respectTransparency false

/-- Apply the pointwise argument of ShiftDiagram to the given lift, so the
zero-face calculation can use this very same section. -/
private theorem faceHomotopy
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (label X))
    (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀) (hv : Vertical q β)
    (χ : Base.{u + 2} ⊗ Δ[1] ⟶ catInfinity.{u + 1})
    (hχ : ClassifiesLargeCocartesianFibration (sliceMap q β h) χ) :
    AreHomotopic (SSet.ι₀ ≫ χ) (SSet.ι₁ ≫ χ) := by
  have he : IsEquivalenceEdge (curry χ) := by
    rw [isEquivalenceEdge_iff_pointwise, uncurry_curry]
    intro j
    obtain ⟨g, hg, het⟩ := classifiedShift X q hclass j
    obtain ⟨_, L, _, _, _, _, hL, hEq, _⟩ := actualVertical q β h j hq hv hg het
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
        verticalEdge j ≫ χ = catInfinityEdgeOf F :=
      ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    obtain ⟨a, d, ha, hd, hw⟩ := hχ.areEquivalentFunctors_edge (verticalEdge j) hL hF
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1).Quasicategory :=
      (quasicategory_ulift_iff _).2 D.2
    change IsEquivalenceEdge (verticalEdge j ≫ χ)
    rw [hF]
    apply (isIso_homMk_catInfinity_iff_categoricalEquivalences F).2
    apply (categoricalEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} F).1
    exact categoricalEquivalences.of_precomp a _ ha
      ((categoricalEquivalences_iff_of_areHomotopic hw).1
        (categoricalEquivalences.comp_mem L d hEq hd))
  let : ((ihom Base.{u + 2}).obj catInfinity.{u + 1}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hi := edgeIso_of_invStruct (curry χ) ((isIso_homMk_iff_nonempty_invStruct _).1 he)
  have hs : (functionSpaceVertexEquiv _ _).symm (edgeSource (curry χ)) = SSet.ι₀ ≫ χ :=
    curry_vertex χ _
  have ht : (functionSpaceVertexEquiv _ _).symm (edgeTarget (curry χ)) = SSet.ι₁ ≫ χ :=
    curry_vertex χ _
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← hs, ← ht,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hi

/-- The one-face has the shifted Cartesian classifier. The two forgetful
comparisons refer to the same lift β, before and after passing to sections.
The coCartesian classifier of the relative slice is an explicit input. -/
private theorem shiftedFaceClass
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (one : {s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections q : SSet.{u + 2}) s})
    (hpoint : ∀ j : Δ[0] ⟶ Base, ∃ y : (pullback q j) _⦋0⦌, IsFinal _ y ∧
      (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q j = j ≫ sectionMap q one.val)
    (hBC : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Base,
      IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
        BaseChange q e)
    (hclass : IsCartesianClassifiedBy q (label X)) :
    ∃ (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
      (U : (cartesianSections q : SSet.{u + 2}) _⦋0⦌)
      (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U),
      let s := lifted q β h
      let f := zeroForget q baseCylinder s shift zeroBase
      let r := oneProjection q baseCylinder s
      let cmp := cartesianSectionOneFaceComparison q hq.1 β h U hU
      Vertical q β ∧ IsCocartesianFibration (sliceMap q β h) ∧
      f ≫ pullback.snd q shift = zeroProjection q baseCylinder s ∧
      f ≫ pullback.fst q shift =
        pullback.fst (sliceMap q β h) SSet.ι₀ ≫ ShiftSlice.forget q baseCylinder s ≫
          pullback.fst q baseCylinder ∧
      categoricalEquivalences f ∧
      IsBicartesianFibration r ∧
      categoricalEquivalences cmp ∧
      cmp ≫ cartesianSectionsOneForget q hq.1 β h U hU =
        simplicialOvercategoryProjection (SSet.const U) ∧
      (∀ j, cmp ≫ cartesianSectionsEvaluation r j ≫
          oneForgetAt q baseCylinder s oneBase (SSet.const j) =
        simplicialOvercategoryProjection (SSet.const U) ≫ cartesianSectionsEvaluation q j) ∧
      ∀ χ : Base.{u + 2} ⊗ Δ[1] ⟶ catInfinity.{u + 1},
        ClassifiesLargeCocartesianFibration (sliceMap q β h) χ →
        AreHomotopic (SSet.ι₀ ≫ χ) (SSet.ι₁ ≫ χ) ∧
        CartesianFibrationsEquivalent r (pullback.snd q shift) ∧
        ClassifiesLargeCartesianFibration r (shift ≫ label X) := by
  obtain ⟨β, h, U, hv, hp, hU, hover, hleg, hf, _, hzero⟩ :=
    shiftedZeroFace X hX q hq one hpoint hBC
  have hr := oneProjection_isBicartesian q hq β h U hU
  refine ⟨β, h, U, hU, hv, hp, hover, hleg, hf, hr,
    cartesianSectionOneFaceComparison_categoricalEquivalence q hq.1 β h U hU,
    cartesianSectionOneFaceComparison_forget q hq.1 β h U hU,
    cartesianSectionOneFaceComparison_evaluation q hq.1 β h U hU, ?_⟩
  intro χ hχ
  have hw := faceHomotopy X q hq hclass β h hv χ hχ
  have h₁ := hχ.of_isPullback (IsPullback.of_hasPullback _ SSet.ι₁)
  have ht := (hzero χ hχ).1.of_areHomotopic hw
  have hc := hclass.classifiesLargeCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback q shift)
  have he := cartesianFibrationsEquivalent_of_op_of_bicartesian hr.1 hr.2 hc.1 ht.1
    (h₁.cartesianFibrationsEquivalent_op ht)
  exact ⟨hw, he, .of_cartesianFibrationsEquivalent hr.1 hc he⟩

end HigherToposTheory.ShiftSection
