import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite

example : List Lean.Name := [
  ``sigmaPresheaf,
  ``sigmaElementsProj,
  ``sigmaElementsIso,
  ``sigmaElementsEquiv,
  ``sigmaElementsEquiv_functor_obj,
  ``sigmaElementsEquiv_functor_map_hom,
  ``sigmaElementsEquiv_functor_comp_π,
  ``sigmaElementsEquiv_inverse_comp_π,
  ``nerveMap_sigmaElementsEquiv_functor_comp_π,
  ``nerveMap_sigmaElementsEquiv_inverse_comp_π,
  ``isIso_nerveMap_sigmaElementsEquiv,
  ``isCategoricalEquivalence_nerveMap_sigmaElementsEquiv]
