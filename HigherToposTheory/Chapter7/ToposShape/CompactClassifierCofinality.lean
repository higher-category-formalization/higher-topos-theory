module

public import HigherToposTheory.Chapter5.PresentableCorepresentability.CompactRestriction
public import HigherToposTheory.Chapter7.ToposShape.ProSpaces

import all HigherToposTheory.Chapter5.AccessibilityRankRecognition
import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import all HigherToposTheory.Chapter5.PresentableCorepresentability.CompactRestriction
import all HigherToposTheory.Chapter5.PresentableCorepresentability.SmallCompactTotal
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SmallProObjects
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# The compact classifier of a pro-space

In the construction before [HTT Remark 7.1.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734),
a small cofinal diagram on the opposite of the classifying total space indexes the
local-systems limit. The restriction to the native compact spaces is already initial
at the rank witnessing continuity of the given functor.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories
  (leftFibrations isKappaSmall_aleph0_iff quasicategory_op quasicategory_ulift_iff)
open HigherToposTheory.PresentableCorepresentability

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

private theorem compactPresentations_spaces {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasCompactColimitPresentations spaces.{u} κ := by
  obtain ⟨_, B, _, _, f, _, hcompact, hgen⟩ := isKappaAccessibleQuasicategory_spaces hκ
  intro x
  obtain ⟨K, hsmall, hfilt, d, c, hc, hcol, ⟨hi⟩⟩ := hgen x
  have hapex : colimitConeApex c = c.app (op ⦋0⦌) (simplicialRightConeVertex K) :=
    SSet.yonedaEquiv_comp _ _
  obtain ⟨r, hr, ht, hlim⟩ := exists_colimit_with_apex_of_iso c hcol x
    (eqToIso (congrArg HomotopyCategory.mk hapex) ≪≫ hi)
  refine ⟨K, hsmall, hfilt, r, hlim, ht, fun k ↦ ?_⟩
  rw [hr, hc]
  exact hcompact (d.app (op ⦋0⦌) k)

/-- The strict classifier projection of the given functor on spaces. -/
abbrev proSpaceClassifierProjection (F : spaces.{u} ⟶ spaces.{u}) :=
  pullback.snd pointedSpacesProjection F

private theorem leftFibrations_proSpaceClassifier (F : spaces.{u} ⟶ spaces.{u}) :
    leftFibrations (proSpaceClassifierProjection F) :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection

private theorem isKappaCofiltered_proSpaceClassifier {F : spaces.{u} ⟶ spaces.{u}}
    (hF : IsLeftExact F) :
    IsKappaCofiltered (pullback pointedSpacesProjection F) Cardinal.aleph0.{u + 1} := by
  let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact (isKappaLeftExact_iff_isKappaCofiltered_pointedPullback
    ((FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits spaces.{u}.op).2
      admitsFiniteColimits_op_spaces) F).1 hF

/-- At a rank of continuity of a left exact functor on spaces, the comma of its native
compact classifier over any vertex of the original total is cofiltered. -/
theorem isKappaCofiltered_compactProSpaceClassifier_over
    {F : spaces.{u} ⟶ spaces.{u}} (hF : IsLeftExact F) {κ : Cardinal.{u}}
    (hκ : IsSmallKappaContinuous.{u + 1, u, u} F κ)
    (x : (pullback pointedSpacesProjection F) _⦋0⦌) :
    IsKappaCofiltered (pullback
      (pullback.fst (proSpaceClassifierProjection F) (presentableCompactSubcategory spaces.{u} κ).ι)
      (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ _))) Cardinal.aleph0.{u + 1} :=
  isKappaCofiltered_presentableCompactSlice_over (leftFibrations_proSpaceClassifier F)
    (Relation.EqvGen.refl _) hκ (compactPresentations_spaces hκ.domain.isRegular)
    (isKappaCofiltered_proSpaceClassifier hF) x

/-- The native compact restriction of the classifier is initial at every rank
witnessing continuity of the original left exact functor. -/
theorem isCofinal_op_compactProSpaceClassifier
    {F : spaces.{u} ⟶ spaces.{u}} (hF : IsLeftExact F) {κ : Cardinal.{u}}
    (hκ : IsSmallKappaContinuous.{u + 1, u, u} F κ) :
    IsCofinal (opFunctor.map
      (pullback.fst (proSpaceClassifierProjection F) (presentableCompactSubcategory spaces.{u} κ).ι)) :=
  isCofinal_op_presentableCompactSlice (leftFibrations_proSpaceClassifier F)
    (Relation.EqvGen.refl _) hκ (compactPresentations_spaces hκ.domain.isRegular)
    (isKappaCofiltered_proSpaceClassifier hF)

/-- An accessible left exact functor has an initial native compact restriction
at a rank witnessing its accessibility. -/
theorem IsProSpace.exists_initial_compactClassifier
    {F : spaces.{u} ⟶ spaces.{u}} (hF : IsProSpace F) :
    ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
      IsCofinal (opFunctor.map
        (pullback.fst (proSpaceClassifierProjection F) (presentableCompactSubcategory spaces.{u} κ).ι)) := by
  obtain ⟨κ, hκ⟩ := hF.isAccessible
  have hc := (isSmallKappaContinuous_iff_isKappaContinuousOfSize F κ).2 hκ
  exact ⟨κ, hc, isCofinal_op_compactProSpaceClassifier hF.isLeftExact hc⟩

/-- The restriction to compact spaces at the given continuity rank is cofiltered.
Use a finite limit in the original spaces and replace the lifted apex by a compact stage. -/
theorem isKappaCofiltered_compactProSpaceClassifier
    {F : spaces.{u} ⟶ spaces.{u}} (hF : IsLeftExact F) {κ : Cardinal.{u}}
    (hκ : IsSmallKappaContinuous.{u + 1, u, u} F κ) :
    IsKappaCofiltered (presentableCompactSlice (proSpaceClassifierProjection F) κ)
      Cardinal.aleph0.{u + 1} := by
  let p := proSpaceClassifierProjection F
  let A := presentableCompactSubcategory spaces.{u} κ
  let : A.toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hp := leftFibrations_proSpaceClassifier F
  let : (presentableCompactSlice p κ).Quasicategory :=
    leftFibrationTotal_quasicategory (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp)
  apply isKappaCofiltered_of_leftCones Cardinal.isRegular_aleph0
  intro K hK j
  let : K.Finite := (isKappaSmall_aleph0_iff K).1 hK
  let d := (j ≫ pullback.fst p A.ι) ≫ p
  obtain ⟨v, hv⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    admitsFiniteColimits_op_spaces K d
  let q := simplicialOvercategoryVertexEquiv d v
  exact exists_leftCone_lift_to_presentableCompactSlice hp (Relation.EqvGen.refl _)
    hκ (compactPresentations_spaces hκ.domain.isRegular) j q.val q.property
    (hF.isLimitDiagram_postcomp inferInstance ((isInfinityLimit_iff_isLimitDiagram d v).1 hv))

/-- The compact classifier admits a small cofiltered model whose comparison into
the original classifier is initial. The comparison factors through the literal
compact restriction at the given continuity rank. -/
theorem exists_small_cofinal_op_compactProSpaceClassifier
    {F : spaces.{u} ⟶ spaces.{u}} (hF : IsLeftExact F) {κ : Cardinal.{u}}
    (hκ : IsSmallKappaContinuous.{u + 1, u, u} F κ) :
    ∃ (I : SSet.{u}) (j : (SSet.uliftFunctor.{u + 1, u}).obj I ⟶
        presentableCompactSlice (proSpaceClassifierProjection F) κ),
      IsKappaFiltered I.op Cardinal.aleph0.{u} ∧ categoricalEquivalences j ∧
        IsCofinal (opFunctor.map
          (j ≫ pullback.fst (proSpaceClassifierProjection F) (presentableCompactSubcategory spaces.{u} κ).ι)) := by
  let p := proSpaceClassifierProjection F
  let A := presentableCompactSubcategory spaces.{u} κ
  let T := presentableCompactSlice p κ
  have hA : IsEssentiallySmallQuasicategory.{u} A.toSSet := by
    change IsEssentiallySmallQuasicategory.{u} (kappaCompactObjects.{u + 1, u, u} spaces.{u} κ).toSSet
    exact isAccessibleQuasicategory_spaces.isEssentiallySmallQuasicategory_kappaCompactObjects κ
  obtain ⟨I, hI, j, hj⟩ := isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1
    (essentiallySmall_compactSlice (leftFibrations_proSpaceClassifier F) (Relation.EqvGen.refl _) hA)
  have hjop := (categoricalEquivalences_op_iff j).2 hj
  have hT := isKappaCofiltered_compactProSpaceClassifier hF hκ
  let : T.op.Quasicategory := hT.1
  let : ((SSet.uliftFunctor.{u + 1, u}).obj I).Quasicategory := (quasicategory_ulift_iff I).2 hI
  let : ((SSet.uliftFunctor.{u + 1, u}).obj I).op.Quasicategory := quasicategory_op
  have hIlift := (isKappaFiltered_iff_of_iso (uliftOpIso.{u, u + 1} I) _).1
    ((isKappaFiltered_iff_of_categoricalEquivalence hjop).2 hT)
  have hIopLarge : IsKappaFiltered I.op Cardinal.aleph0.{u + 1} :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff I.op _).1
        ((isKappaFiltered_iff_shared _ _).1 hIlift))
  have hIop : IsKappaFiltered I.op Cardinal.aleph0.{u} := by
    apply (isKappaFiltered_lift_iff.{u, u, u + 1} I.op Cardinal.aleph0).1
    simpa only [Cardinal.lift_aleph0] using hIopLarge
  refine ⟨I, j, hIop, hj, ?_⟩
  rw [Functor.map_comp]
  exact (isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hjop)).comp
    (isCofinal_op_compactProSpaceClassifier hF hκ)

end

end HigherToposTheory.ToposShape
