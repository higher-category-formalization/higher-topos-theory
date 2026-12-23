module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

example {C : Type} [SmallCategory C] {S : Set ((Δ[1] : SSet.{0}) ⟶ nerve C)}
    (hS : IsSaturated.{0, 1} S) :
    IsSourceWeaklySaturated.{1} (ordinaryNerveMorphismProperty S) :=
  hS.ordinaryNerveMorphismProperty_isSourceWeaklySaturated

example {C : Type 1} [SmallCategory C] {S : Set ((Δ[1] : SSet.{1}) ⟶ nerve C)}
    (hS : IsSaturated.{1, 0} S) :
    IsSourceWeaklySaturated.{0} (ordinaryNerveMorphismProperty S) :=
  hS.ordinaryNerveMorphismProperty_isSourceWeaklySaturated
