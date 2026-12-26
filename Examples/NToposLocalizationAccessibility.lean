module

import all Examples.NToposTopologicalLocalizations
import Examples.RankZeroLocalizationAccessibility
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter6.AdjunctionUniverseLift
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
import HigherToposTheory.Chapter6.NToposLocalizationAccessibility
import HigherToposTheory.Chapter6.NToposRemarks
import HigherToposTheory.Chapter6.PresheafLeftExactness

/-!
# Examples for HTT Remark 6.4.1.2

Restricted sheafification on the opens of a point supplies a localization at each finite rank
in a larger ambient universe. At rank zero, the three-element sieve frame gives a reflector
that moves the bottom sieve to the middle sieve and still distinguishes the middle and top.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory
open LeftExactInfinityCategories (isLeftExact_of_categoricalEquivalences)
open HigherToposTheoryExamples.NToposTopologicalLocalizations (opensPUnitTopology
  opensPUnit_topologicalLocalization)
open scoped Simplicial

namespace HigherToposTheoryExamples.NToposLocalizationAccessibility

private abbrev TruncatedPresheaves (n : ℕ) (C : SSet.{0}) :=
  (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{0, 2} C)).toSSet

set_option backward.isDefEq.respectTransparency false in
/-- Restricted sheafification on the opens of a point is accessible at every finite rank
with site and cardinal universe `0` and ambient universe `2`. -/
theorem opensPUnit_truncatedSheafification_accessible (n : ℕ) :
    let C := nerve (Opens PUnit.{1})
    let X := PresheafAmbient.ambientLift.{0, 2}.obj (truncatedSiteSheaves n opensPUnitTopology)
    ∃ (L : TruncatedPresheaves n C ⟶ X) (R : X ⟶ TruncatedPresheaves n C),
      IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L ∧
        ∃ κ : Cardinal.{0}, IsKappaContinuousOfSize (L ≫ R) κ := by
  intro C X
  obtain ⟨L, ⟨R, hAdj, hR⟩, hLex, _⟩ := opensPUnit_topologicalLocalization n
  let U := PresheafAmbient.ambientLift.{0, 2}
  let P₀ := (truncatedObjects ((n : ℤ) - 1) (presheaves C)).toSSet
  let e : U.obj P₀ ≅ TruncatedPresheaves n C :=
    truncatedObjectsUliftIso.{1, 2} (presheaves C) ((n : ℤ) - 1)
  let : P₀.Quasicategory := hLex.1
  let : (truncatedSiteSheaves n opensPUnitTopology).Quasicategory := hLex.2.1
  let : (TruncatedPresheaves n C).Quasicategory :=
    (isNTopos_truncatedPresheaves.{0, 2} C n).quasicategory
  let : (U.obj P₀).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff P₀).2 inferInstance
  have hAdj' : IsQuasicategoryLeftAdjoint (e.inv ≫ U.map L) (U.map R ≫ e.hom) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso e.symm) hAdj.ulift
  have hR' : SimplicialMap.IsFullyFaithful (U.map R ≫ e.hom) :=
    AccessibleLocalization.isFullyFaithful_comp ((isFullyFaithful_ulift_iff.{1, 2} R).2 hR)
      (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso _))
  have hLex' : IsLeftExact (e.inv ≫ U.map L) :=
    (isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.inv)).comp
      ((isLeftExact_ulift_iff.{1, 2} L).2 hLex)
  exact ⟨_, _, hAdj', hR', hLex',
    exists_isKappaContinuousOfSize_truncatedPresheafLocalization C n hAdj' hR' hLex'⟩

open RankZeroLocalizationAccessibilityExample

/-- The sieve reflection on the two-object chain is accessible, changes a vertex, and has two
vertices with distinct images. -/
theorem chainTruncatedPresheafLocalization_accessible :
    let P := (truncatedObjects (-1) (PresheafAmbient.presheaves.{0, 1} chainSite)).toSSet
    let X := nerve (ULift.{1} ChainFixedSieve)
    ∃ (L : P ⟶ X) (R : X ⟶ P),
      IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L ∧
        (∃ κ : Cardinal.{0}, IsKappaContinuousOfSize (L ≫ R) κ) ∧
        (∃ x : P _⦋0⦌, (L ≫ R).app (op ⦋0⦌) x ≠ x) ∧
        ∃ x y : P _⦋0⦌, (L ≫ R).app (op ⦋0⦌) x ≠ (L ≫ R).app (op ⦋0⦌) y := by
  intro P X
  let L := chainJoinZeroReflection.presheafReflector
  obtain ⟨R, hAdj, hR, hLex, _, hMid, hTop, _, hMidTop, hMove, _⟩ :=
    chainLocalization_support_and_filtered_colimit
  let e := rankZeroPresheavesAmbientIso chainSite
  let L' := e.hom ≫ L
  let R' := R ≫ e.inv
  let : P.Quasicategory := (isNTopos_truncatedPresheaves.{0, 1} chainSite 0).quasicategory
  let : (SubterminalPresheaves chainSite).toSSet.Quasicategory := hLex.1
  have hAdj' : IsQuasicategoryLeftAdjoint L' R' :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso e) hAdj
  have hR' : SimplicialMap.IsFullyFaithful R' := AccessibleLocalization.isFullyFaithful_comp hR
    (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _))
  have hLex' : IsLeftExact L' :=
    (isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.hom)).comp hLex
  have hEval (x) :
      e.hom.app (op ⦋0⦌) ((L' ≫ R').app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x)) =
        (L ≫ R).app (op ⦋0⦌) x := by
    change (e.inv ≫ (L' ≫ R') ≫ e.hom).app (op ⦋0⦌) x = _
    have hComp : e.inv ≫ (L' ≫ R') ≫ e.hom = L ≫ R := by
      simp only [L', R', Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hComp]
  refine ⟨L', R', hAdj', hR', hLex',
    exists_isKappaContinuousOfSize_truncatedPresheafLocalization chainSite 0 hAdj' hR' hLex', ?_, ?_⟩
  · refine ⟨e.inv.app (op ⦋0⦌) (subterminalOfSieveVertex sieveBot), fun h ↦ hMove ?_⟩
    simpa only [hEval, Iso.inv_hom_id_app_apply] using congrArg (e.hom.app (op ⦋0⦌)) h
  · refine ⟨e.inv.app (op ⦋0⦌) (subterminalOfSieveVertex sieveZero),
      e.inv.app (op ⦋0⦌) (subterminalOfSieveVertex sieveTop), fun h ↦ hMidTop ?_⟩
    have hSupport :
        presheaves.supportSieve (((L ≫ R).app (op ⦋0⦌) (subterminalOfSieveVertex sieveZero)).val) =
          presheaves.supportSieve (((L ≫ R).app (op ⦋0⦌) (subterminalOfSieveVertex sieveTop)).val) := by
      simpa only [hEval] using
        congrArg (fun x ↦ presheaves.supportSieve (e.hom.app (op ⦋0⦌) x).val) h
    exact hMid.symm.trans (hSupport.trans hTop)

end HigherToposTheoryExamples.NToposLocalizationAccessibility
