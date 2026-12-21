module

import HigherToposTheory

/-! The strict-fiber coproduct and restriction lifting API is public at the Book root. -/

open HigherToposTheory

example : List Lean.Name := [
  ``CofiberedObjectFiber,
  ``CofiberedArrowLift,
  ``IsCofiberedInSets,
  ``IsCofiberedInSets.lift,
  ``IsCofiberedInSets.extension_obj_map_ι,
  ``IsCofiberedInSets.extension_map_app,
  ``IsCofiberedInSets.extensionAdjunction,
  ``IsCofiberedInSets.injectiveFibrations_restriction,
  ``IsCofiberedInSets.injectiveFibrations_restriction_of_isLocallyPresentable]
