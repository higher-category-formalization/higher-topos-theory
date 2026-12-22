module

import HigherToposTheory.Chapter3.RelativeNerveStraighteningEquivalence

open HigherToposTheory.RelativeNerve

example : List Lean.Name :=
  [``ordinaryOppositePresheafFunctor,
    ``component_ordinaryOppositePresheafFunctor_map,
    ``relativeNerveToCoherentUnstraighteningNat,
    ``relativeNerveStraighteningComparison,
    ``homEquiv_relativeNerveStraighteningComparison,
    ``markedRelativeNerveStraighteningComparison_app_hom,
    ``straighteningSimplexCone,
    ``straighteningSimplexValue,
    ``straighteningSimplexValue_comparison,
    ``straighteningSimplexValue_comparison_toInput,
    ``coherentStraightening_hom_ext,
    ``eq_relativeNerveStraighteningComparison,
    ``simplicialGeometricWeakEquivalences_of_absoluteCartesianEquivalences,
    ``absoluteCartesianEquivalences_markedRelativeNerveStraighteningComparison,
    ``simplicialGeometricWeakEquivalences_relativeNerveStraighteningComparison]
