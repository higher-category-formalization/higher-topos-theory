module

import all HigherToposTheory.Chapter4.OriginalStrictConeRecognitionTheorem
import all HigherToposTheory.Chapter4.OriginalThinConeFibrantLimit
import all HigherToposTheory.Chapter4.OriginalThinConeHomReplacement
import all Examples.OriginalThinConeRecognition
import all Examples.OriginalThinYonedaCylinderComparison
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalReplacementSupport
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment

/-!
The two moving legs remain distinct after the same actual injective
factorization, even in geometric localization.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictEnrichedCocone
open scoped Simplicial

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance (priority := 2000) :
    EnrichedCategory SSet.{0} SSet.{0} := MonoidalClosed.enrichedCategorySelf SSet.{0}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{0} SSet.{0} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

private abbrev D := OppositePresheafDiagrams Shape Target

private abbrev M := nativeInjective (I := Shape) (C := Target)

local instance : ModelCategory D := M.model

private def movingReplacement :=
  MorphismProperty.factorizationData (trivialCofibrations D) (fibrations D)
    (terminal.from (originalOppositeRepresentableDiagram diagram))

private theorem movingReplacement_fibrant : IsFibrant movingReplacement.Z :=
  (isFibrant_iff_of_isTerminal movingReplacement.p terminalIsTerminal).2
    ((fibration_iff _).2 movingReplacement.hp)

local instance : HasTerminal (Presheaves (EnrichedCat.of SSet.{0} Shape)) := hasTerminal_nativePresheaves _

private abbrev movingEvaluatedHomReplacement :=
  evaluatedOriginalHomReplacement movingReplacement.i movingReplacement.hi movingReplacement_fibrant apex

private abbrev movingHomTest (b : Bool) :=
  (movingCocone b).homLimitComparison apex movingEvaluatedHomReplacement.hom

private theorem movingHomTest_projection (b : Bool) :
    movingHomTest b ≫ SimplicialPresheaf.strictLimitProjection (P :=
      evaluatedReplacementDiagram movingReplacement.Z apex) movingIndex.unop =
      (movingCocone b).homConeComponent apex movingIndex.unop ≫
        originalReplacementComponentValue movingReplacement.i apex movingIndex := by
  exact (evaluatedReplacementHomLimit_projection diagram (movingCocone b) movingReplacement.i apex
    movingIndex.unop).trans (((movingCocone b).originalReplacementTransformation_value
      movingReplacement.i apex movingIndex).eq)

private theorem movingReplacementValue_geometric :
    simplicialGeometricWeakEquivalences
      (originalReplacementComponentValue movingReplacement.i apex movingIndex) := by
  have h := movingEvaluatedHomReplacement.weakEquivalence movingIndex.unop
  rw [show movingEvaluatedHomReplacement.hom =
    evaluateOriginalReplacement diagram movingReplacement.i apex from rfl,
    evaluateOriginalReplacement_value] at h
  exact h

private theorem movingHomTests_distinctOnComponents :
    mapπ₀ (movingHomTest true) ≠ mapπ₀ (movingHomTest false) := by
  intro h
  let p := SimplicialPresheaf.strictLimitProjection
    (P := evaluatedReplacementDiagram movingReplacement.Z apex) movingIndex.unop
  let r := originalReplacementComponentValue movingReplacement.i apex movingIndex
  let e := (eId SSet.{0} apex).app (op ⦋0⦌) PUnit.unit
  have h' : mapπ₀ (movingHomTest true ≫ p) (π₀.mk e) =
      mapπ₀ (movingHomTest false ≫ p) (π₀.mk e) := by
    rw [mapπ₀_comp_apply, mapπ₀_comp_apply, h]
  rw [movingHomTest_projection, movingHomTest_projection, mapπ₀_comp_apply, mapπ₀_comp_apply] at h'
  have hi : Function.Injective (mapπ₀ r) :=
    ((isIso_iff_bijective (π₀Functor.map r)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _ movingReplacementValue_geometric)).injective
  have hp := hi h'
  rw [mapπ₀_mk, mapπ₀_mk] at hp
  let read : π₀ TwoPoints → Bool :=
    π₀.lift id (fun _ _ edge ↦ edge.src_eq.symm.trans edge.tgt_eq)
  have hv (b : Bool) : ((movingCocone b).homConeComponent apex movingIndex.unop).app (op ⦋0⦌) e = b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{0} source apex) (op ⦋0⦌)) b
  have hb := congrArg read hp
  change read (π₀.mk (((movingCocone true).homConeComponent apex movingIndex.unop).app _ e)) =
    read (π₀.mk (((movingCocone false).homConeComponent apex movingIndex.unop).app _ e)) at hb
  rw [hv true, hv false] at hb
  exact Bool.noConfusion (show true = false from hb)

/-- At the identity of the fixed apex, the two legs give different
components of the strict limit of the single evaluated replacement. -/
private theorem movingLegsGiveDistinctLocalizedHomTests :
    toSimplicialGeometricHomotopyCategory.map (movingHomTest true) ≠
      toSimplicialGeometricHomotopyCategory.map (movingHomTest false) := by
  intro h
  let L := toSimplicialGeometricHomotopyCategory
  let P := Localization.lift π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components L
  let η := Localization.fac π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components L
  have h' : (L ⋙ P).map (movingHomTest true) = (L ⋙ P).map (movingHomTest false) :=
    congrArg P.map h
  have hπ : π₀Functor.map (movingHomTest true) = π₀Functor.map (movingHomTest false) := by
    apply (cancel_epi (η.hom.app ((movingCocone true).pt ⟶[SSet.{0}] apex))).1
    simpa only [← η.hom.naturality] using congrArg
      (· ≫ η.hom.app (SimplicialPresheaf.strictLimit movingEvaluatedHomReplacement.diagram)) h'
  apply movingHomTests_distinctOnComponents
  funext a
  simpa only [π₀Functor, TypeCat.hom_ofHom, TypeCat.Fun.mk_apply] using (ConcreteCategory.congr_hom (C := Type 0) hπ a)


private theorem movingShape_hKan (x y : Shape) : (x ⟶[SSet.{0}] y).KanComplex := by
  cases x
  cases y
  exact kanComplex_const PUnit

private theorem movingLeg_mate_not_weakEquivalence (b : Bool)
    (R : InjectivePresheafReplacement (homConeTarget (F := diagram) apex)) :
    ¬ simplicialGeometricWeakEquivalences ((movingCocone b).conicalReplacementMate apex R) := by
  intro hMate
  have hEvaluated :=
    ((movingCocone b).conicalReplacementMate_weakEquivalence_iff_of_replacements
      apex R movingEvaluatedHomReplacement).1 hMate
  have hGeo : simplicialGeometricWeakEquivalences (movingHomTest b) :=
    ((movingCocone b).conicalReplacementMate_weakEquivalence_iff apex
      movingEvaluatedHomReplacement).1 hEvaluated
  have hSurj : Function.Surjective (mapπ₀ (movingHomTest b)) :=
    ((isIso_iff_bijective (π₀Functor.map (movingHomTest b))).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _ hGeo)).surjective
  let : Subsingleton (π₀ ((movingCocone b).pt ⟶[SSet.{0}] apex)) := ⟨fun a d ↦ by
    obtain ⟨a, rfl⟩ := π₀.mk_surjective a
    obtain ⟨d, rfl⟩ := π₀.mk_surjective d
    exact congrArg π₀.mk (show a = d from Subsingleton.elim (α := PUnit) a d)⟩
  let : Subsingleton (π₀ (SimplicialPresheaf.strictLimit movingEvaluatedHomReplacement.diagram)) :=
    ⟨fun a d ↦ by
      obtain ⟨a, rfl⟩ := hSurj a
      obtain ⟨d, rfl⟩ := hSurj d
      exact congrArg (mapπ₀ (movingHomTest b)) (Subsingleton.elim a d)⟩
  exact movingHomTests_distinctOnComponents (funext fun _ ↦ Subsingleton.elim _ _)

/-- The two Boolean legs fail the nerve-colimit test even when each probe uses
its own native replacement. At the apex, transport to the evaluated replacement
detects the two distinct target components. -/
private theorem movingLeg_doesNotExhibitNerveColimit (b : Bool) :
    ¬ IsColimitDiagram (movingCocone b).nerve := by
  let replacements (W : Target) : InjectivePresheafReplacement (homConeTarget (F := diagram) W) :=
    Classical.choice (exists_nativeInjectivePresheafReplacement _)
  intro h
  have hMates := ((movingCocone b).isColimitDiagram_nerve_iff_conicalReplacementMate
    movingTarget_hKan movingShape_hKan replacements).1 h
  exact movingLeg_mate_not_weakEquivalence b (replacements apex) (hMates apex)
