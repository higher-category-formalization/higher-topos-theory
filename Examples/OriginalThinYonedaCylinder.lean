module

import all HigherToposTheory.Chapter4.OriginalThinYonedaCylinder
import all Examples.OriginalThinConeRecognition

/-!
The two supplied cocones have identical apex and base. Their mixed
evaluation maps distinguish the two original leg points.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift toUnit)
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local instance (priority := 2000) :
    EnrichedCategory SSet.{0} SSet.{0} := MonoidalClosed.enrichedCategorySelf SSet.{0}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{0} SSet.{0} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

private def mixedEvaluationAtOriginalIndex (b : Bool) :=
  let A := StrictEnrichedCocone.originalRepresentableDiagonal (I := Shape) apex
  let G := StrictEnrichedCocone.originalOppositeRepresentableDiagram diagram
  let H := movingIndex ⟶[SSet.{0}] movingIndex
  let p : 𝟙_ SSet.{0} ⟶ hom A.toEnrichedFunctor G.toEnrichedFunctor :=
    StrictSimplicialDiagrams.homEquiv A G (movingCocone b).originalRepresentableTransformation
  lift (toUnit H ≫ p) (𝟙 H) ≫ evalHom A.toEnrichedFunctor G.toEnrichedFunctor movingIndex movingIndex

theorem originalMixedEvaluationsDistinguishLegs :
    mixedEvaluationAtOriginalIndex true ≠ mixedEvaluationAtOriginalIndex false := by
  intro he
  have ht := (movingCocone true).originalMixedEvaluation movingIndex movingIndex
  have hf := (movingCocone false).originalMixedEvaluation movingIndex movingIndex
  change mixedEvaluationAtOriginalIndex true = _ at ht
  change mixedEvaluationAtOriginalIndex false = _ at hf
  have h := ht.symm.trans (he.trans hf)
  have hu : eId SSet.{0} movingIndex ≫ toUnit _ = 𝟙 _ :=
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  apply movingLegsGiveDistinctOriginalPoints
  have hh := congrArg (fun f ↦ eId SSet.{0} movingIndex ≫ f) h
  simpa only [← Category.assoc, hu, Category.id_comp] using hh
