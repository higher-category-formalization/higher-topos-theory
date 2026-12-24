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
    ``straighteningDiagram,
    ``unstraighteningDiagram,
    ``straighteningDiagramAdjunction,
    ``unstraighteningDiagramOppositeIso,
    ``unstraighteningDiagramLeftIso,
    ``isQuillenAdjunction_straighteningDiagram,
    ``exists_straighteningDiagramQuillenAdjunction,
    ``relativeNerveToUnstraighteningDiagram,
    ``oppositeOver_map_relativeNerveToUnstraighteningDiagram,
    ``relativeNerveToUnstraighteningDiagram_cocartesianEquivalence,
    ``relativeNerveToUnstraighteningDiagram_cocartesianEquivalence_of_isFibrant,
    ``simplicialGeometricWeakEquivalences_of_absoluteCartesianEquivalences,
    ``absoluteCartesianEquivalences_markedRelativeNerveStraighteningComparison,
    ``simplicialGeometricWeakEquivalences_relativeNerveStraighteningComparison]
