module

import all HigherToposTheory.Chapter4.OriginalThinYonedaCylinderComparison
import all HigherToposTheory.Chapter4.OriginalThinConeEvaluation
import all HigherToposTheory.Chapter4.OriginalThinYonedaCone
import all Examples.OriginalThinConeRecognition
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
The exact original cylinder comparison for the two cocones with distinct
enriched legs and common index and apex.
-/

open CategoryTheory Limits EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedModel

private theorem movingTarget_hKan (x y : Target) : (x ⟶[SSet.{0}] y).KanComplex := by
  cases x <;> cases y
  · exact kanComplex_const PUnit
  · exact kanComplex_const Bool
  · change (⊥_ SSet.{0}).KanComplex
    let Z : SSet.{0} := (SimplicialObject.const (Type 0)).obj PEmpty
    let hZ : IsInitial Z := Functor.isInitialConst _ Types.isInitialPEmpty
    exact LeanFormalizations.Quasicategories.kanComplex_of_iso (initialIsInitial.uniqueUpToIso hZ).hom
  · exact kanComplex_const PUnit

theorem movingOriginalThinYonedaCylinder (b : Bool) :
    SSet.yonedaEquiv.symm ((movingCocone b).originalEvaluatedRepresentableEdge movingTarget_hKan).edge =
      (movingCocone b).originalThinYonedaConeArrow movingTarget_hKan :=
  (movingCocone b).originalEvaluatedRepresentableEdge_eq_thinConeArrow movingTarget_hKan
