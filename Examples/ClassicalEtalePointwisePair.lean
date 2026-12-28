module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBaseNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedApexNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedComponentReadback
import all HigherToposTheory.Chapter7.ClassicalEtaleNamedEvaluationAction
import all HigherToposTheory.Chapter7.ClassicalEtaleNamedSourceAction
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents
import all Examples.ClassicalEtalePointwiseObstruction
import all Examples.ClassicalEtaleBooleanDetection
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedPostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedApex
import all Examples.ClassicalEtaleCoherentPostnikovMoving
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all Examples.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovRadialTransport
import all HigherToposTheory.Chapter7.ClassicalEtaleProObject
import all HigherToposTheory.Chapter7.EtaleClassicalPostnikovTests
import all HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.ClassicalEtaleCech

/-! Compatible and incompatible base choices for the same pointwise cone extension. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality
  HoyoisFullDHI

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def chartedAllowed (K : KanCat.{0}) : allowedBase K :=
  let J := topology movingBase
  let hx := terminalIsTerminal (C := Site movingBase)
  let S := fixedGlobalSectionsSiteData J
  ⟨chartedBoundedSourceBaseEdge J hx S.I S.hIcof S.hIw S.dI K,
    chartedBoundedSourceBaseEdge_isIso J hx S.I S.hIcof S.hIw S.dI K⟩

private theorem chartedAllowed_lift (K : KanCat.{0}) :
    allowedLift (chartedAllowed K) = chartedApex movingBase K := rfl

private theorem allowedLegs {K : KanCat.{0}} (b : allowedBase K) :
    IsIso (homMk (allowedLift b)) ∧ ReadsOriginalLegs movingBase b.val (allowedLift b) :=
  ⟨allowedLift_iso b, originalApexComparison_readsLegs movingBase b.val b.property⟩

/-- The same radial as in the Boolean obstruction, with the test left variable. -/
private def allowedRadial {K : KanCat.{0}} (b : allowedBase K) (h : TruncatedTest K)
    (j : (OriginalIndex movingBase)ᵒᵖ) :=
  letI := allowedLift_iso b
  liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests movingBase K) j) ≫
    (connectedSourceIso movingBase K).hom ≫
    (postnikovTestLift movingBase K h ≪≫ spacesπ₀.mapIso (asIso (homMk (allowedLift b)))).inv

private theorem allowedRadial_bool (b : allowedBase boolTest) (j : (OriginalIndex movingBase)ᵒᵖ) :
    allowedRadial b booleanTruncated j = pointwiseRadial (allowedLift b) (allowedLift_iso b) j :=
  (Category.assoc _ _ _).symm

private theorem chartedAllowed_radial (K : KanCat.{0}) (h : TruncatedTest K)
    (j : (OriginalIndex movingBase)ᵒᵖ) :
    allowedRadial (chartedAllowed K) h j = chartedPostnikovRadial movingBase K h j := rfl

private theorem chartedAllowed_natural {Y Z : KanCat.{0}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z) (j : (OriginalIndex movingBase)ᵒᵖ) :
    liftTestTypes.map ((connectedClassicalTestMap movingBase (kanTestToHomotopy.map f)).app j) ≫
        allowedRadial (chartedAllowed Z) hz j =
      allowedRadial (chartedAllowed Y) hy j ≫ postnikovWeakTestMap movingBase f hy hz :=
  chartedPostnikovRadial_natural movingBase f hy hz j

private theorem chartedAllowed_zero (j : (OriginalIndex movingBase)ᵒᵖ) :
    ¬ failsAt (chartedAllowed boolTest) j := by
  have h := chartedAllowed_natural boolZero booleanTruncated booleanTruncated j
  rw [allowedRadial_bool] at h
  exact fun fail ↦ fail h

private def zeroBaseSquare (b : allowedBase boolTest) : Prop :=
  let J := topology movingBase
  let x := ⊤_ (Site movingBase)
  chartedEvaluatedCoefficient J (X := x) boolZero ≫ homMk b.val =
    homMk b.val ≫ chartedSourceCoefficient J (X := x) boolZero

private theorem chartedAllowed_base_zero : zeroBaseSquare (chartedAllowed boolTest) := by
  let J := topology movingBase
  let hx := terminalIsTerminal (C := Site movingBase)
  let S := fixedGlobalSectionsSiteData J
  have h := chartedBoundedSourceBase_naturality J hx S.I S.hIcof S.hIw S.dI boolZero
  rw [← chartedBoundedSourceBaseEdge_class] at h
  exact h

open HoyoisDegreeZero SliceClassification in
private theorem zeroBaseSquare_apex (b : allowedBase boolTest) (hb : zeroBaseSquare b) :
    liftedEvalApexMap movingBase boolZero ≫ πEdge (allowedLift b) =
      πEdge (allowedLift b) ≫ sourceApexMap movingBase boolZero := by
  let J := topology movingBase
  let x := ⊤_ (Site movingBase)
  let : (BoundedMappingIndex J x).Quasicategory :=
    (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered (HypercoverIndex.ObjectClass.split J x)).1
  let : (D movingBase).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have he := chartedEvalApexMap_eq movingBase boolZero
  have hs := chartedSourceApexMap_eq movingBase boolZero
  unfold chartedEvaluatedApexMap namedEvaluatedApexMap at he
  dsimp only at he hs
  rw [← he, ← hs]
  refine originalApexComparison_components_square movingBase b.val b.val _ _
    (allowedLegs b).2 (allowedLegs b).2 _ _
    (fun j ↦ spacesπ₀.map (stageValueHom (chartedEvaluatedCoefficient J boolZero) j))
    (fun j ↦ spacesπ₀.map (stageValueHom (chartedSourceCoefficient J boolZero) j))
    (fun j ↦ apexComponentsMap_leg (T := D movingBase) _ _ j)
    (fun j ↦ apexComponentsMap_leg (T := D movingBase) _ _ j) ?_
  intro j
  unfold zeroBaseSquare at hb
  have h := congrArg (fun g ↦ stageValueHom g j) hb
  rw [stageValueHom_comp, stageValueHom_comp, stageValueHom_edge] at h
  simpa only [← CategoryTheory.Functor.map_comp] using congrArg spacesπ₀.map h

private theorem zeroBaseSquare_radial (b : allowedBase boolTest) (hb : zeroBaseSquare b)
    (j : (OriginalIndex movingBase)ᵒᵖ) : ¬ failsAt b j := by
  let t := pointwiseToSource (allowedLift b) (allowedLift_iso b)
  have h : zeroWeak ≫ t.hom = t.hom ≫ sourceApexMap movingBase boolZero := by
    simp only [zeroWeak, t, pointwiseToSource, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
    rw [← Category.assoc, postnikovTestLift_coefficient, Category.assoc,
      zeroBaseSquare_apex b hb, Category.assoc]
  intro fail
  apply fail
  change liftTestTypes.map ((boolAction boolZero).app j) ≫ boolLeg j ≫ t.inv =
    (boolLeg j ≫ t.inv) ≫ zeroWeak
  apply (cancel_mono t.hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, h, Category.assoc, Iso.inv_hom_id_assoc]
  exact connectedSourceIso_coefficient movingBase boolZero j

/-- The families use the same cone extension everywhere and agree even on the
base away from the Boolean coefficient. Compare both on one original chart. -/
private theorem movingPointwisePair :
    ∃ (c : ConnectedAffineSplitEtaleIndex movingBase) (f g : splitActual movingBase c ⟶ movingTarget)
      (B : ∀ K : KanCat.{0}, allowedBase K),
      let j := op ((strictToRefinementClass movingBase).obj c)
      f ≠ g ∧ (∀ K, K ≠ boolTest → B K = chartedAllowed K) ∧
      (∀ K, IsIso (homMk (allowedLift (B K))) ∧
        ReadsOriginalLegs movingBase (B K).val (allowedLift (B K)) ∧
        IsIso (homMk (allowedLift (chartedAllowed K))) ∧
        ReadsOriginalLegs movingBase (chartedAllowed K).val (allowedLift (chartedAllowed K))) ∧
      zeroBaseSquare (chartedAllowed boolTest) ∧ ¬ zeroBaseSquare (B boolTest) ∧
      ¬ failsAt (chartedAllowed boolTest) j ∧ failsAt (B boolTest) j := by
  classical
  obtain ⟨c, f, g, e, hfg, _, hf⟩ := movingPointwiseFailure
  let B := Function.update chartedAllowed boolTest e
  refine ⟨c, f, g, B, hfg, fun K h ↦ Function.update_of_ne h _ _,
    fun K ↦ ⟨(allowedLegs _).1, (allowedLegs _).2, allowedLegs _⟩,
    chartedAllowed_base_zero, ?_, chartedAllowed_zero _, ?_⟩
  · rw [show B boolTest = e from Function.update_self _ _ _]
    exact fun h ↦ zeroBaseSquare_radial e h _ hf
  · rw [show B boolTest = e from Function.update_self _ _ _]
    exact hf

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
