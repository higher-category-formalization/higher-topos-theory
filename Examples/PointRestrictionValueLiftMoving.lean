module

import HigherToposTheory.Chapter7.PointRestrictionValueLift
import Examples.DisjointEtaleDiscretePostnikovMoving
import HigherToposTheory.Chapter7.DisjointEtaleChartSectionUnit

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

private abbrev liftIndex := SSet.uliftFunctor.{u + 2, u + 1}

/-- Restrict the coherent comparison along the original two-summand scheme swap. -/
example (L : Type u) [Field L] :
    AreHomotopic
      (mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm (spaces.ofKan onePointSpace.{u})))
        (twoSummandSwapTest L ≫ chartSectionsFunctor Two.{u}))
      (liftIndex.map (twoSummandSwapTest L ≫ chartSectionsFunctor Two.{u}) ≫ spacesValueUniverseLift.{u}) := by
  have h := directSingularPointDiagram_areHomotopic_valueLift.{u}.comp_left
    (liftIndex.map (twoSummandSwapTest L ≫ chartSectionsFunctor Two.{u}))
  rw [directSingularPointDiagram, map_mappingSpaceDiagram, SSet.comp_const, Category.comp_id] at h
  exact h
