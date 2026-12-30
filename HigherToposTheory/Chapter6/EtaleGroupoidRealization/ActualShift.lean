module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FinalLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ReindexZero
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RestrictionComp
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DescendSlice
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

open BicartesianDualClassification ProperGeometricMorphisms CartesianSections
open PresentableSectionLocalization
set_option backward.isDefEq.respectTransparency false

private theorem sectionOfEquivalent {A B C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : A ⟶ B} {G : C ⟶ D}
    (h : AreEquivalentFunctors F G) (hG : IsEtaleInverseImage G) :
    SectionSlicePresentation F := by
  obtain ⟨U, e, hE, hAdj⟩ := hG
  obtain ⟨a, b, ha, hb, hw⟩ := h
  have := quasicategory_simplicialOvercategory U
  refine ⟨C, inferInstance, U, a, b ≫ e, _, ha,
    categoricalEquivalences.comp_mem _ _ hb hE, hAdj, ?_⟩
  simpa only [Category.assoc] using hw.comp_right e

/-- The only remaining input here concerns restriction along the terminal shift.
The evaluation on the prescribed realization, including the final section, is fixed. -/
private theorem actualShift
    (hShift : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})),
      IsGroupoidObject (X ≫ rTopEt.{u}.ι) →
      ∀ {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q),
      IsCartesianClassifiedBy q (inverseImages X) →
      ∀ one : {s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌ //
        IsFinal (cartesianSections q : SSet.{u + 2}) s},
        (∀ j : Δ[0] ⟶ Base, ∃ y : (pullback q j) _⦋0⦌, IsFinal _ y ∧
          (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q j = j ≫ sectionMap q one.val) →
        IsEtaleInverseImage (cartesianSectionsRestriction q hq.1 shift))
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V) :
    SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V) ∈
      rTopEt.{u}.obj (op ⦋1⦌) := by
  refine groupoidZeroLeg_of_sectionPresentation ?_ X V hX hV
  intro Y W hY hW
  let Q := legProjection W
  let i := (opFunctorCompOpFunctorIso.app Base.{u + 2}).inv
  let q := pullback.snd Q i
  obtain ⟨⟨hc, hq, hres⟩, ⟨one, hp⟩, he⟩ := reindexedZeroEvaluation Y W hW
  have ht := areEquivalentFunctors_cartesianSectionsRestriction_shift_evaluation q hq.1
    shiftCone shiftCone_diagram shiftCone_vertex
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1) hres
  have hq' := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q shift) hq.1
  let hSec : (cartesianSections q : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hq.1
  let hShiftSec : (cartesianSections (pullback.snd q shift) : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hq'
  let hFib : (pullback q (SSet.const (X := (Δ[0] : SSet.{u + 2})) zeroVertex)).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hq.1 _
  change AreEquivalentFunctors (cartesianSectionsEvaluation q zeroVertex) _ at he
  have hh := @AreEquivalentFunctors.symm _ _ _ _ _ _ hSec hShiftSec hSec hFib ht
  have hf := he.symm
  have hhh := hf.trans hh
  exact @sectionOfEquivalent _ _ _ _ hSec hShiftSec _ _ hhh (hShift Y hY q hq hc one hp)

end HigherToposTheory.ShiftSection
