module

import all Examples.ClassicalEtaleBooleanTwist
import all Examples.ClassicalEtaleBooleanDetection
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedPostnikovNaturality
import all Examples.ClassicalEtaleCoherentPostnikovMoving
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all Examples.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovRadialTransport
import all HigherToposTheory.Chapter7.ClassicalEtaleProObject
import all HigherToposTheory.Chapter7.EtaleClassicalPostnikovTests
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
import all Examples.ClassicalEtaleCech

/-! The pointwise hypotheses leave the base equivalence free. This tests their
sufficiency without identifying the twisted witness with the library selection. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private def pointwiseToSource (A : ApexComparison movingBase boolTest) (hA : IsIso (homMk A)) :=
  postnikovTestLift movingBase boolTest booleanTruncated ≪≫ spacesπ₀.mapIso (asIso (homMk A))

private abbrev pointwiseRadial (A : ApexComparison movingBase boolTest) (hA : IsIso (homMk A))
    (j : (OriginalIndex movingBase)ᵒᵖ) :=
  boolLeg j ≫ (pointwiseToSource A hA).inv

/-- The parameterized radial specializes to the exact old comparison. -/
private theorem pointwiseRadial_chosen (j : (OriginalIndex movingBase)ᵒᵖ) :
    pointwiseRadial (chosenApex movingBase boolTest)
      (exists_boundedSourceCone_legComparison boolTest (chosenBase movingBase boolTest)
        (exists_boundedSourceComparison boolTest).choose_spec).choose_spec.1 j =
      connectedPostnikovRadial movingBase boolTest booleanTruncated j := by
  let A := chosenApex movingBase boolTest
  have hA : IsIso (homMk A) := (exists_boundedSourceCone_legComparison boolTest
    (chosenBase movingBase boolTest) (exists_boundedSourceComparison boolTest).choose_spec).choose_spec.1
  apply (cancel_mono (pointwiseToSource A hA).hom).1
  rw [pointwiseRadial, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (connectedPostnikovRadial_readback movingBase boolTest booleanTruncated j).symm

private abbrev zeroWeak :=
  postnikovWeakTestMap movingBase boolZero booleanTruncated booleanTruncated

private abbrev chartIso := chartedPostnikovToSource movingBase boolTest booleanTruncated

private theorem zeroWeak_chart :
    zeroWeak ≫ chartIso.hom = chartIso.hom ≫ sourceApexMap movingBase boolZero := by
  simp only [chartIso, zeroWeak, chartedPostnikovToSource, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  rw [← Category.assoc, postnikovTestLift_coefficient, Category.assoc,
    chartedOriginalApex_natural, Category.assoc]

private theorem twistedRadial_failure (A : ApexComparison movingBase boolTest)
    (hA : IsIso (homMk A))
    (ht : πEdge A = πEdge (chartedApex movingBase boolTest) ≫ sourceApexMap movingBase boolFlip)
    (j : (OriginalIndex movingBase)ᵒᵖ) (x : boolDiagram.obj j) :
    let y := (boolAction boolFlip).app j x
    pointwiseRadial A hA j (ULift.up ((boolAction boolZero).app j y)) ≠
      zeroWeak (pointwiseRadial A hA j (ULift.up y)) := by
  dsimp only
  let t := pointwiseToSource A hA
  let s := sourceApexMap movingBase boolFlip
  let z := sourceApexMap movingBase boolZero
  let y := (boolAction boolFlip).app j x
  let r := pointwiseRadial A hA j
  have h : t.hom = chartIso.hom ≫ s := by
    change (postnikovTestLift movingBase boolTest booleanTruncated).hom ≫ πEdge A =
      ((postnikovTestLift movingBase boolTest booleanTruncated).hom ≫
        πEdge (chartedApex movingBase boolTest)) ≫ s
    rw [ht, Category.assoc]
  have hr (w : boolDiagram.obj j) : t.hom (r (ULift.up w)) = boolLeg j (ULift.up w) := by
    change t.hom (t.inv (boolLeg j (ULift.up w))) = _
    rw [Iso.inv_hom_id_apply]
  have hy : chartIso.hom (r (ULift.up y)) = boolLeg j (ULift.up x) := by
    have hs : IsIso s := by
      rw [← Iso.inv_comp_eq] at h
      rw [← h]
      infer_instance
    apply (asIso s).toEquiv.injective
    change s (chartIso.hom _) = s _
    rw [← types_comp_apply, ← h, hr]
    exact (boolLeg_action j x boolFlip).symm
  intro he
  have hw := congrArg (fun u ↦ t.hom u) he
  change t.hom (r (ULift.up ((boolAction boolZero).app j y))) = t.hom (zeroWeak (r (ULift.up y))) at hw
  rw [hr, h, types_comp_apply chartIso.hom s, ← types_comp_apply zeroWeak chartIso.hom,
    zeroWeak_chart, types_comp_apply chartIso.hom, hy] at hw
  apply boolLeg_noncommuting j x
  exact hw.symm.trans ((boolLeg_action j y boolZero).symm.trans
    (congrArg (fun w ↦ z w) (boolLeg_action j x boolFlip).symm))

private theorem booleanPointwiseObstruction :
    ∃ (e : BaseComparison movingBase boolTest) (he : IsIso (homMk e))
      (A : ApexComparison movingBase boolTest) (hA : IsIso (homMk A)),
      A = originalApexComparison movingBase e he ∧ ReadsOriginalLegs movingBase e A ∧
      ∀ j : (OriginalIndex movingBase)ᵒᵖ,
        liftTestTypes.map ((boolAction boolZero).app j) ≫ pointwiseRadial A hA j ≠
          pointwiseRadial A hA j ≫ zeroWeak := by
  obtain ⟨e, he, ht⟩ := permittedBooleanTwist
  let A := originalApexComparison movingBase e he
  have hA : IsIso (homMk A) := (exists_boundedSourceCone_legComparison boolTest e he).choose_spec.1
  have hl := originalApexComparison_readsLegs movingBase e he
  refine ⟨e, he, A, hA, rfl, hl, ?_⟩
  intro j h
  apply twistedRadial_failure A hA (ht A hl) j (falseClass j)
  dsimp only
  rw [← types_comp_apply _ zeroWeak, ← h]
  rfl

private abbrev allowedBase (K : KanCat.{0}) :=
  {e : BaseComparison movingBase K // IsIso (homMk e)}

private abbrev allowedLift {K : KanCat.{0}} (b : allowedBase K) :=
  originalApexComparison movingBase b.val b.property

private theorem allowedLift_iso {K : KanCat.{0}} (b : allowedBase K) :
    IsIso (homMk (allowedLift b)) :=
  (exists_boundedSourceCone_legComparison K b.val b.property).choose_spec.1

private abbrev failsAt (b : allowedBase boolTest) (j : (OriginalIndex movingBase)ᵒᵖ) :=
  let r := pointwiseRadial (allowedLift b) (allowedLift_iso b) j
  liftTestTypes.map ((connectedClassicalTestMap movingBase (kanTestToHomotopy.map boolZero)).app j) ≫ r ≠
    r ≫ postnikovWeakTestMap movingBase boolZero booleanTruncated booleanTruncated

/-- A single assignment on all coefficients. Only the Boolean base is replaced.
The cone extension operation stays fixed, including on the modified coefficient. -/
private theorem pointwiseFamilyObstruction :
    ∃ E : ∀ K : KanCat.{0}, allowedBase K,
      (∀ K, K ≠ boolTest → (E K).val = chosenBase movingBase K) ∧
      (∀ K, IsIso (homMk (allowedLift (E K))) ∧
        ReadsOriginalLegs movingBase (E K).val (allowedLift (E K))) ∧
      ∀ j, failsAt (E boolTest) j := by
  classical
  obtain ⟨e, he, A, hA, hEq, _, fail⟩ := booleanPointwiseObstruction
  subst A
  let old : ∀ K : KanCat.{0}, allowedBase K := fun K ↦
    ⟨chosenBase movingBase K, (exists_boundedSourceComparison K).choose_spec⟩
  let E := Function.update old boolTest (⟨e, he⟩ : allowedBase boolTest)
  refine ⟨E, ?_, fun K ↦ ⟨allowedLift_iso _, originalApexComparison_readsLegs movingBase _ _⟩, ?_⟩
  · intro K h
    rw [show E K = old K from Function.update_of_ne h _ _]
  · rw [show E boolTest = ⟨e, he⟩ from Function.update_self _ _ _]
    exact fail

private theorem movingPointwiseFailure :
    ∃ (b : ConnectedAffineSplitEtaleIndex movingBase) (f g : splitActual movingBase b ⟶ movingTarget)
      (e : allowedBase boolTest),
      f ≠ g ∧ ReadsOriginalLegs movingBase e.val (allowedLift e) ∧
      failsAt e (op ((strictToRefinementClass movingBase).obj b)) := by
  obtain ⟨b, f, g, hfg, _⟩ := movingCechRefinements
  obtain ⟨E, _, hl, hf⟩ := pointwiseFamilyObstruction
  exact ⟨b, f, g, E boolTest, hfg, (hl _).2, hf _⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
