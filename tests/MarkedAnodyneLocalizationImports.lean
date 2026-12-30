module

import HigherToposTheory.Chapter1.QuillenAdjunctionMates
import HigherToposTheory.Chapter3.MarkedAnodyneLocalization
import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedEquivalence

open HigherToposTheory

example : List Lean.Name :=
  [``IsQuillenAdjunction.rightDerivedIsoOfFibrant,
    ``IsQuillenAdjunction.weakEquivalenceCriterion_iff_of_fibrant,
    ``IsQuillenAdjunction.weakEquivalence_of_homEquiv_eq_unit_comp,
    ``MarkedSSet.cartesianEquivalences_le_of_markedAnodyne,
    ``RelativeNerve.component_ordinaryOppositeMarkedPresheafFunctor_map,
    ``RelativeNerve.ordinaryOppositeMarkedPresheafFunctor_isEquivalence]
