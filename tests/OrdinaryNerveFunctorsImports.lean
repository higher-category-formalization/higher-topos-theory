module

import HigherToposTheory.Chapter6.DiscretePresheaves
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors

open HigherToposTheory

example : List Lean.Name :=
  [``nerveMap_nerveFunctorPreimage, ``homotopyCategoryNerveEquivalence,
    ``homotopyCategoryNerveEquivalence_functor_obj,
    ``isQuasicategoryLeftAdjoint_nerveMap_iff, ``isFullyFaithful_nerveMap_iff,
    ``categoricalEquivalences_nerveMap, ``isLeftExact_iff_isKappaCofiltered_pullback,
    ``isLeftExact_nerveMap_iff_representablyFlat, ``isLeftExact_nerveMap_iff_preservesFiniteLimits,
    ``IsCofinal.isColimitDiagram_comp_nerveMap,
    ``isColimitDiagram_comp_nerveMap_of_isCardinalAccessible, ``isIso_pre_nerveAdjunction_unit,
    ``exists_categoricalEquivalence_truncatedPresheaves_nerve]
