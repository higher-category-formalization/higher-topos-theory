module

import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalReplacementSupport
import all HigherToposTheory.Chapter4.OriginalConeReplay.VerifiedOriginalDiagonalComparison
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalOppositeEvaluationBase
import all HigherToposTheory.Chapter4.OriginalConeReplay.VerifiedOriginalPairComparison
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralDiagramEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativePresheafEvaluation
import HigherToposTheory.Chapter1.CoherentRealizationOpposite

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

universe u

local instance (priority := 2000) diagonalKanOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) diagonalKanEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance diagonalKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}

local notation "B" => EnrichedCat.of SSet C
local notation "Idx" => NativeCoherentOpposite.O (EnrichedCat.of SSet I)
local notation "Psh" => StrictEnrichedCocone.Presheaves (NativeCoherentOpposite.O B)
local notation "D" => EnrichedFunctorCategory SSet Idx Psh

local instance diagonalCoefficientModel : ModelCategory Psh :=
  (coefficientProjectiveModel (NativeCoherentOpposite.O B)).model

/-- At the literal diagonal representable and the supplied injectively
fibrant replacement, the right-mapping comparison with the specified
evaluation is invertible in the geometric localization. -/
theorem originalOppositeDiagonalReplacement_evaluation_isIso
    [ModelCategory SmallSimplicialCategory.{u}]
    (hc : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (hw₀ : weakEquivalences SmallSimplicialCategory.{u} = JoyalBergner.bergnerWeakEquivalences)
    (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex)
    [(enrichedNerve (StrictSimplicialDiagrams.coefficientSupport B).FullSubcategory).Quasicategory]
    [(functorSimplicialSet ((SSet.uliftFunctor.{u + 1,u}).obj (SimplicialNerve I).op)
      (enrichedNerve (StrictSimplicialDiagrams.coefficientSupport B).FullSubcategory)).Quasicategory]
    (W : C) {R : D} (r : covariantRepresentableDiagram (F := F) ⟶ R)
    (hr : letI := (nativeInjective (I := I) (C := C)).model; trivialCofibrations D r)
    (hR : letI := (nativeInjective (I := I) (C := C)).model; IsFibrant R) :
    let P := StrictSimplicialDiagrams.literalSupport B Idx
    let U := StrictSimplicialDiagrams.coefficientSupport B
    let X : P.FullSubcategory := diagonalRepresentableObject (I := I) hK W
    let Y : P.FullSubcategory := originalFibrantReplacementObject hK r hr hR
    let E := evaluationEnrichedCategory Idx P
    let x := diagramVertex Idx P X
    let y := diagramVertex Idx P Y
    let ev := evaluateOriginal Idx P U (fun G i ↦ G.property i) (originalOppositeRealizationMap I)
    ∃ h : IsIso (coherentNerveRightMappingToHom (C := E) x y),
      IsIso (evaluatedEnrichedHom (C := E) ev x y h) := by
  exact originalDiagonalReplacement_evaluation_isIso hc hw₀ hK (originalOppositeRealizationMap I)
    (originalOppositeRealizationMap_weakEquivalence I hI) W r hr hR

end

end HigherToposTheory.StrictEnrichedCocone
