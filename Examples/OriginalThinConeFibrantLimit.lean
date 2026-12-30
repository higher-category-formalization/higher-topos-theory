module

import all HigherToposTheory.Chapter4.OriginalThinConeFibrantLimit
import all HigherToposTheory.Chapter4.OriginalThinConeHomReplacement
import all Examples.OriginalThinConeRecognition
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalReplacementSupport

/-!
The one-object diagram, the two-point forward Hom, and the apex come from
the moving-leg example. The two legs give distinct maps even after transport
of the native Hom test to the strict limit.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictEnrichedCocone
open scoped Simplicial

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance (priority := 2000) :
    EnrichedCategory SSet.{0} SSet.{0} := MonoidalClosed.enrichedCategorySelf SSet.{0}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{0} SSet.{0} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

private abbrev identityReplacement := 𝟙 (originalOppositeRepresentableDiagram diagram)

private def movedNativeTest (b : Bool) :
    (apex ⟶[SSet.{0}] apex) ⟶
      SimplicialPresheaf.strictLimit
        (evaluatedReplacementDiagram (originalOppositeRepresentableDiagram diagram) apex) :=
  let B := NativeCoherentOpposite.O (EnrichedCat.of SSet.{0} Target)
  letI : EnrichedOrdinaryCategory SSet.{0} (OppositePresheafDiagrams Shape Target) :=
    diagramEnrichedOrdinaryCategory (V := SSet.{0}) (C := Shapeᵒᵖ) (A := Presheaves B)
  let A := originalRepresentableDiagonal (I := Shape) apex
  (SimplicialPresheaf.nativeYonedaIso (op apex : B) (originalRepresentable apex)).inv ≫
    diagonalHom Shapeᵒᵖ (A := Presheaves B) (originalRepresentable apex) (originalRepresentable apex) ≫
    eHomWhiskerLeft SSet.{0} A ((movingCocone b).originalReplacementTransformation identityReplacement) ≫
    (evaluatedReplacementHomLimitIso (originalOppositeRepresentableDiagram diagram) apex).hom

private theorem movedNativeTest_projection (b : Bool) :
    movedNativeTest b ≫ SimplicialPresheaf.strictLimitProjection (P := evaluatedReplacementDiagram
      (originalOppositeRepresentableDiagram diagram) apex) movingIndex.unop =
      (movingCocone b).homConeComponent apex movingIndex.unop := by
  let P := evaluatedReplacementDiagram (originalOppositeRepresentableDiagram diagram) apex
  have h := evaluatedReplacementHomLimit_comparison (movingCocone b) identityReplacement apex
  change movedNativeTest b = (movingCocone b).homLimitComparison apex
    (evaluateOriginalReplacement diagram identityReplacement apex) at h
  refine (congrArg (fun f : (apex ⟶[SSet.{0}] apex) ⟶ SimplicialPresheaf.strictLimit P ↦
    f ≫ SimplicialPresheaf.strictLimitProjection (P := P) movingIndex.unop) h).trans ?_
  refine (evaluatedReplacementHomLimit_projection diagram (movingCocone b) identityReplacement apex
    movingIndex.unop).trans ?_
  refine ((movingCocone b).originalReplacementTransformation_value identityReplacement apex movingIndex).eq.trans ?_
  unfold identityReplacement originalReplacementComponentValue
  dsimp only
  rw [component_id, component_id]
  exact Category.comp_id _

/-- The strict-limit comparison retains the original moving leg. -/
theorem movingLegsGiveDistinctStrictLimitTests : movedNativeTest true ≠ movedNativeTest false := by
  intro h
  have hp := congrArg (fun f ↦ f ≫ SimplicialPresheaf.strictLimitProjection
    (P := evaluatedReplacementDiagram (originalOppositeRepresentableDiagram diagram) apex)
    movingIndex.unop) h
  rw [movedNativeTest_projection, movedNativeTest_projection] at hp
  let d := op ⦋0⦌
  let e := (eId SSet.{0} apex).app d PUnit.unit
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app hp d) e
  simp only [homConeComponent, eHomWhiskerRight, Equiv.apply_symm_apply] at h'
  have value (b : Bool) :
      (eComp SSet.{0} source apex apex).app d ((movingLeg b).app d PUnit.unit, e) = b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{0} source apex) d) b
  exact Bool.noConfusion ((value true).symm.trans (h'.trans (value false)))

/-- The moving diagram has a replacement obtained by factoring its actual
representable family and then evaluating that factorization. -/
theorem movingDiagram_hasEvaluatedFibrantReplacement :
    letI : HasTerminal (Presheaves (EnrichedCat.of SSet.{0} Shape)) := hasTerminal_nativePresheaves _
    Nonempty (InjectivePresheafReplacement (homConeTarget (F := diagram) apex)) := by
  let : HasTerminal (Presheaves (EnrichedCat.of SSet.{0} Shape)) := hasTerminal_nativePresheaves _
  let D := OppositePresheafDiagrams Shape Target
  let : ModelCategory D := (nativeInjective (I := Shape) (C := Target)).model
  let P : D := originalOppositeRepresentableDiagram diagram
  let d := MorphismProperty.factorizationData (trivialCofibrations D) (fibrations D) (terminal.from P)
  have h : IsFibrant d.Z :=
    (isFibrant_iff_of_isTerminal d.p terminalIsTerminal).2 ((fibration_iff _).2 d.hp)
  exact ⟨evaluatedOriginalHomReplacement d.i d.hi h apex⟩

end
