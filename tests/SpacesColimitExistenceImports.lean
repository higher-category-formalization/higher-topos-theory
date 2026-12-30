module

import HigherToposTheory.Chapter4.SpacesColimitExistence

/-! The colimit of a small diagram of spaces, from the module on these colimits alone. -/

open CategoryTheory HigherToposTheory SSet

universe u

example {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ spaces.{u}) :
    ∃ c, IsInfinityColimit p c :=
  exists_isInfinityColimit_spaces p
