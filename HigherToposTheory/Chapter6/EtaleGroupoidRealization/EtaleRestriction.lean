module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ChartAdjunction
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftCharts
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LeftChart
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RightChart
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FaceClass
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CartRestriction
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CoCartRestriction
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SectionMap
import HigherToposTheory.Chapter5.PresentableSectionLocalization
import HigherToposTheory.Chapter6.EtaleGeometricMorphisms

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

open PresentableSectionLocalization

private theorem etaleRestrictionOfBaseChange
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
    IsEtaleInverseImage (cartesianSectionsRestriction q hq.1 shift) := by
  obtain ⟨β, h, U, hU, hv, hp, _, _, hf, hr, _⟩ :=
    shiftedFaceClass X hX q hq one hpoint hBC hclass
  let s := lifted q β h
  let a := zeroProjection q baseCylinder s
  let b := oneProjection q baseCylinder s
  let r := pullback.snd q shift
  let p := (ihom Base).map q
  let t := curry baseCylinder
  let m := pullback.snd p t
  have hp' : IsBicartesianFibration p := isBicartesianFibration_ihom_map hq Base
  have hm : IsCartesianFibration m :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p t) hp'.1
  have hn : IsCocartesianFibration m :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p t) hp'.2
  let : InnerFibration m := hm.innerFibration
  let hM : (correspondenceFiber m 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd m (chartPoint 0))
  let hN : (correspondenceFiber m 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd m (chartPoint 1))
  let I := strictIntervalCorrespondence m
  obtain ⟨F, hF⟩ := I.exists_isAssociatedLeft hn
  obtain ⟨G, hG⟩ := I.exists_isAssociatedRight hm
  have adj : IsQuasicategoryLeftAdjoint F G := ⟨⟨I, hM, hN, hm, hn⟩, hF, hG⟩
  obtain ⟨i, j, hi, hj, i₀, j₁⟩ := shiftCharts q hq.1
  obtain ⟨E₀, E₁, e₀, e₁, ec, hc, left⟩ :=
    actualLeftChartComparison_of_charts X q hq hclass β h hv U hU hp hf i i₀ j j₁
  let g := cartesianSectionsRestriction q hq.1 shift
  have right : AreHomotopic (j ≫ G) (g ≫ i) := by
    obtain ⟨H, over, H₀, H₁, cart⟩ := cartesianShiftRestriction q hq.1
    refine rightChart hp'.1 t (g ≫ i) j H over ?_ ?_ (fun x ↦ (cart x).2) G hG
    · rw [Category.assoc, i₀]
      simpa only [g, sectionInclusion, Category.assoc] using H₀
    · exact H₁.trans j₁.symm
  have ha : IsCartesianFibration a := (zeroFaceSectionMap q hq.1 β h hp hf).1
  have hq' : IsCartesianFibration r :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q shift) hq.1
  let : (cartesianSections q : SSet.{u+2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hq.1
  let : (cartesianSections r : SSet.{u+2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hq'
  let : (cartesianSections a : SSet.{u+2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration ha
  let : (cartesianSections b : SSet.{u+2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hr.1
  exact chartAdjunction g U i j hi hj F G adj E₀ E₁
    (cartesianSectionsOneForget q hq.1 β h U hU)
    (cartesianSectionOneFaceComparison q hq.1 β h U hU)
    e₀ e₁ ec hc (left F hF) right

end HigherToposTheory.ShiftSection
