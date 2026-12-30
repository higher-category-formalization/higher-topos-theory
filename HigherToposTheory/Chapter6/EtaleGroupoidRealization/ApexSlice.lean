module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexSections
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RealizationCone
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FaceClass
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SectionSlice
import all HigherToposTheory.Chapter3.BicartesianDualClassification
import all HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction

/-!
HTT 6.3.5.13 (b″), pp. 625–626. Cartesian sections at the given realization
and at the terminal shift. For the shift see Keima Akasaka (@Yonoha),
Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms ShiftSlice

set_option backward.isDefEq.respectTransparency false

/-- Use the marked universal pullback comparison from
`classifiesCartesianFibration_iff_isCartesianClassifiedBy` at the original universe. -/
private theorem markedFaceClassifier {E S : SSet.{u + 1}} {p : E ⟶ S}
    {b : S ⟶ ambientOppositeCatInfinity.{u}}
    (hc : ClassifiesLargeCartesianFibration p b) : IsCartesianClassifiedBy p b := by
  obtain ⟨hp, f, hw, hf, he⟩ := hc
  have hpb := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback ambientUniversalProjection.{u}.hom b)
    isCartesianFibration_ambientUniversalProjection.{u}
  let i := markedUniversalPullbackIsoNatural b
  let m := (MarkedSSet.naturalOverHomEquiv hp hpb).symm ⟨Over.homMk f hw, hf⟩
  have hm : MarkedSSet.IsCartesianEquivalence m :=
    ((cartesianFibrationEquivalence_tfae hp hpb f hw hf).out 1 3).1 he
  exact ⟨hp, m ≫ i.inv, (MarkedSSet.cartesianEquivalences S).comp_mem _ _ hm
    (MarkedSSet.isCartesianEquivalence_of_isIso i.inv)⟩

private noncomputable abbrev liftedTopos (v : Δ[0] ⟶ (rTop.{u} : SSet.{u + 2})) :=
  catInfinity.lift (catInfinity.vertexEquiv (SSet.yonedaEquiv v).val)

/-- Use the actual augmentation vertex of the supplied realization. -/
private theorem apexComparison
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V)
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (label X)) :
    ∃ f : liftedTopos V.augmentationVertex ⟶ (cartesianSections q : SSet.{u + 2}),
      categoricalEquivalences f := by
  have hv := realizationCone_vertex V
  unfold simplicialRightConeVertex at hv
  rw [← SSet.yonedaEquiv_comp, realizationCone_apex] at hv
  unfold liftedTopos
  rw [← hv]
  exact realizationApexSections X V hV (realizationCone_limit hV) q hq hclass

/-- Apply the same comparison to the terminal shift on the one-face fibration. -/
private theorem shiftedApexComparison
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {E : SSet.{u + 2}} (r : E ⟶ Base) (hr : IsBicartesianFibration r)
    (hc : ClassifiesLargeCartesianFibration r (shift ≫ label X)) :
    ∃ g : liftedTopos (SimplicialObjectIn.degree (X ≫ rTopEt.{u}.ι) 0) ⟶
      (cartesianSections r : SSet.{u + 2}), categoricalEquivalences g := by
  obtain ⟨hV, ha, -⟩ := terminalShift_rTopEt_realizes X
  rw [← ha]
  exact apexComparison (shift ≫ X) _ hV r hr (markedFaceClassifier hc)

/-- The identifications on pp. 625–626 for a single lift β. Keep the map
from degree zero to sections of the one-face and the triangle obtained by
inverting the comparison from the ordinary slice. -/
private theorem realizationApexSlice
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V)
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
    ∃ (a : liftedTopos V.augmentationVertex ⟶ (cartesianSections q : SSet.{u + 2}))
      (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
      (U : (cartesianSections q : SSet.{u + 2}) _⦋0⦌)
      (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U),
      let r := oneProjection q baseCylinder (lifted q β h)
      let cmp := cartesianSectionOneFaceComparison q hq.1 β h U hU
      let X₀ := liftedTopos (SimplicialObjectIn.degree (X ≫ rTopEt.{u}.ι) 0)
      let uMap : Δ[0] ⟶ (cartesianSections q : SSet.{u + 2}) := SSet.const U
      categoricalEquivalences a ∧ Vertical q β ∧ IsCocartesianFibration (sliceMap q β h) ∧
      IsBicartesianFibration r ∧ categoricalEquivalences cmp ∧
      ∀ χ : Base.{u + 2} ⊗ Δ[1] ⟶ catInfinity.{u + 1},
        ClassifiesLargeCocartesianFibration (sliceMap q β h) χ →
        ∃ (g : X₀ ⟶ (cartesianSections r : SSet.{u + 2}))
          (b : X₀ ⟶ simplicialOvercategory uMap),
          categoricalEquivalences g ∧ categoricalEquivalences b ∧
          AreHomotopic (b ≫ cmp) g ∧
          AreHomotopic (b ≫ simplicialOvercategoryProjection uMap)
            (g ≫ cartesianSectionsOneForget q hq.1 β h U hU) := by
  obtain ⟨a, ha⟩ := apexComparison X V hV q hq hclass
  obtain ⟨β, h, U, hU, hv, hp, -, -, -, hr, hc, hw, -, hface⟩ :=
    shiftedFaceClass X hX q hq one hpoint hBC hclass
  refine ⟨a, β, h, U, hU, ha, hv, hp, hr, hc, ?_⟩
  intro χ hχ
  let r := oneProjection q baseCylinder (lifted q β h)
  let cmp := cartesianSectionOneFaceComparison q hq.1 β h U hU
  obtain ⟨g, hg⟩ := shiftedApexComparison X r hr (hface χ hχ).2.2
  let : (cartesianSections q : SSet.{u + 2}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hq.1
  let : (cartesianSections r : SSet.{u + 2}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hr.1
  let uMap : Δ[0] ⟶ (cartesianSections q : SSet.{u + 2}) := SSet.const U
  let : (simplicialOvercategory uMap).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨i, hi, hj⟩ := (categoricalEquivalences_iff_exists_inverse cmp).1 hc
  have he := (categoricalEquivalences_iff_exists_inverse i).2 ⟨cmp, hj, hi⟩
  have ht := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hj).comp_left g
  rw [Category.comp_id, ← Category.assoc] at ht
  refine ⟨g, g ≫ i, hg, categoricalEquivalences.comp_mem _ _ hg he, ht, ?_⟩
  have hf := ht.comp_right (cartesianSectionsOneForget q hq.1 β h U hU)
  rw [Category.assoc (g ≫ i), show cmp ≫ _ = _ from hw] at hf
  exact hf

end HigherToposTheory.ShiftSection
