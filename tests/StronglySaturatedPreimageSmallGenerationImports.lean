module

import HigherToposTheory.Chapter6.StronglySaturatedPreimageSmallGeneration

/-! The single module import exposes HTT Proposition 5.5.4.16. -/

open HigherToposTheory

example : List Lean.Name :=
  [ ``IsPresentableQuasicategory
  , ``PresheafAmbient.PreservesSmallColimits
  , ``IsSmallGeneratedStronglySaturated
  , ``IsSmallGeneratedStronglySaturated.preimage ]
