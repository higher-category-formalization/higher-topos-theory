module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FinalLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EtaleBicart
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftLimit

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexSections
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RealizationCone
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter6.FilteredRTopLimits
import HigherToposTheory.Chapter6.LTopEtaleDuality

/-!
HTT 6.3.5.13 (b″), p. 625. Restrict the cone classifier to the original
simplicial index and identify evaluation at [0] with the given augmentation.
The terminal shift convention follows Keima Akasaka (@Yonoha),
Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open BicartesianDualClassification ProperGeometricMorphisms CartesianSections FilteredRTopLimits

set_option backward.isDefEq.respectTransparency false in
private theorem reindexedZeroEvaluation
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V) :
    let c : simplicialLeftCone Base.{u + 2}.op ⟶ catInfinity.{u + 1} :=
      oppositeCoconeDiagram (inverseImageCone V) ≫ (opFunctorCompOpFunctorIso.app _).hom
    let Q := pullback.snd (cartesianClassifierPullback (oppositeLimitConeDiagram c)).hom.hom
      (simplicialRightConeDiagram.app Base.op.op)
    let i := (opFunctorCompOpFunctorIso.app Base.{u + 2}).inv
    let q := pullback.snd Q i
    let a := SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation ≫ V)
    let b := rTopOpToLTop.app (op ⦋1⦌) (opObjEquiv.symm a)
    (∃ hclass : IsCartesianClassifiedBy q (inverseImages X),
       IsBicartesianFibration q ∧
       (let hp := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q shiftCone) hclass.1
        categoricalEquivalences (cartesianSectionsRestriction (pullback.snd q shiftCone) hp
          (simplicialRightConeDiagram.app Base)))) ∧
      (∃ one : {s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌ //
        IsFinal (cartesianSections q : SSet.{u + 2}) s},
        ∀ j : Δ[0] ⟶ Base, ∃ y : (pullback q j) _⦋0⦌, IsFinal _ y ∧
          (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q j = j ≫ sectionMap q one.val) ∧
      AreEquivalentFunctors (cartesianSectionsEvaluation q zeroVertex)
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (edgeInverseImage (Edge.mk' b))) := by
  intro c Q i q a b
  let j := simplicialRightConeDiagram.app Base.{u + 2}.op.op
  have hQpb := isPullback_snd_of_isPullback
    (isPullback_cartesianClassifierPullback (oppositeLimitConeDiagram c)) j
  have hQ : IsCartesianFibration Q :=
    isCartesianFibration_of_isPullback hQpb isCartesianFibration_ambientUniversalProjection
  have hpb := isPullback_snd_of_isPullback hQpb i
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback hpb isCartesianFibration_ambientUniversalProjection
  constructor
  · have hlabel : i ≫ j ≫ oppositeLimitConeDiagram c ≫ catInfinity.oppositeIso.hom =
        inverseImages X := by
      unfold j
      rw [oppositeLimitConeDiagram_diagram_assoc]
      change i ≫ opFunctor.map (simplicialJoinInr _ _ ≫ oppositeCoconeDiagram
        (inverseImageCone V) ≫ _) ≫ _ = _
      rw [oppositeCoconeDiagram_restrict_assoc]
      erw [realizationCone_base hV]
      rfl
    rw [hlabel] at hpb
    have hh : IsCartesianClassifiedBy q (inverseImages X) := markedFaceClassifier ⟨hq, CartesianFibrationsEquivalent.of_iso hpb.isoPullback
      hpb.isoPullback_hom_snd⟩
    exact ⟨hh, bicartesianOfInverseImages X q hh, shiftCone_restriction X q hh⟩
  have hs (s : Base.{u+2} _⦋0⦌) : AreEquivalentFunctors (cartesianSectionsEvaluation q s)
      (cartesianSectionsEvaluation Q (i.app _ s)) := by
    let : (cartesianSections Q : SSet.{u + 2}).Quasicategory :=
      PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hQ
    let : (cartesianSections q : SSet.{u + 2}).Quasicategory :=
      PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hq
    let : (pullback Q (SSet.const (X := (Δ[0] : SSet.{u + 2})) (i.app _ s))).Quasicategory :=
      PresentableSectionLocalization.quasicategory_strictFiber_of_isCartesianFibration hQ _
    let : (pullback q (SSet.const (X := (Δ[0] : SSet.{u + 2})) s)).Quasicategory :=
      PresentableSectionLocalization.quasicategory_strictFiber_of_isCartesianFibration hq _
    have he : AreEquivalentFunctors (cartesianSectionsEvaluation Q (i.app _ s))
        (cartesianSectionsEvaluation q s) := by
      refine ⟨cartesianSectionsRestriction Q hQ i, (strictFiberPullbackIso Q i s).inv,
        categoricalEquivalences_cartesianSectionsRestriction_of_isIso hQ i,
        categoricalEquivalences.of_isIso _, ?_⟩
      erw [← cartesianSectionsRestriction_comp_evaluation Q hQ i s, Category.assoc,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact .refl _
    exact he.symm
  exact ⟨realizationFinalLegs hV q hq hs,
    (hs zeroVertex).trans (restrictedZeroEvaluation V (realizationCone_limit hV))⟩

end HigherToposTheory.ShiftSection
