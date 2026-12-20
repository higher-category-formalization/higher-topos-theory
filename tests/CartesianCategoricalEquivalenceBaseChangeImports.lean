module

public import HigherToposTheory

open CategoryTheory Limits HigherToposTheory SSet

universe u

example : List Lean.Name :=
  [``IsCartesianFibration.isCategoricalEquivalence_pullback_fst,
    ``isCategoricalEquivalence_pullback_fst_of_isCartesianFibration]

example {X : SSet.{u}} {p : X ⟶ coherentIso} (hp : IsCartesianFibration p) :
    SimplicialMap.IsCategoricalEquivalence (pullback.fst p coherentIso.sourceInclusion) :=
  hp.isCategoricalEquivalence_pullback_fst
    (.of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion)
