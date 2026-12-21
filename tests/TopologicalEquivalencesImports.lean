module

import HigherToposTheory.Chapter1.TopologicalEquivalences

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory
open LeanFormalizations.Quasicategories

/-- The abbreviation unfolds to the enriched equivalence of the H-enriched functor. -/
example {C D : TopologicalCategory.{0, 0}}
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{0} C D) :
    IsGeometricEquivalence F ↔ EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F) :=
  Iff.rfl

/-- The equivalence predicate unfolds to invertibility of the path component. -/
example {C : TopologicalCategory.{0, 0}} {x y : C} (f : homSpace x y) :
    IsMorphismEquivalence f ↔ IsIso (classOf f) :=
  Iff.rfl

example : List Lean.Name := [
  ``HigherToposTheory.isIso_toGeometricHomotopyCategory_map_iff,
  ``HigherToposTheory.TopologicalCategory.compareComponentsFullyFaithful,
  ``HigherToposTheory.TopologicalCategory.compareComponents_obj_bijective,
  ``HigherToposTheory.TopologicalCategory.compareComponents_map,
  ``HigherToposTheory.TopologicalCategory.IsGeometricEquivalence,
  ``HigherToposTheory.TopologicalCategory.isFullyFaithful_iff_weakHomotopyEquivalence,
  ``HigherToposTheory.TopologicalCategory.isGeometricEquivalence_iff_weakHomotopyEquivalence,
  ``HigherToposTheory.TopologicalCategory.IsMorphismEquivalence,
  ``HigherToposTheory.TopologicalCategory.isMorphismEquivalence_iff_geometric,
  ``HigherToposTheory.TopologicalCategory.isMorphismEquivalence_underlyingPoint,
  ``HigherToposTheory.TopologicalCategory.exists_isMorphismEquivalence_not_isIso,
  ``HigherToposTheory.TopologicalCategory.unitIntervalMonoid]
