module

import HigherToposTheory

open HigherToposTheory.OrdinaryTruncatedPresheaves

example : List Lean.Name :=
  [``TruncatedPresheaves,
    ``components,
    ``componentsFullyFaithful,
    ``componentsEquivalence,
    ``componentsEquivalence_functor,
    ``representableComponents,
    ``isTruncatedObject_printedYonedaVertex_nerve,
    ``representableComponentsFullyFaithful,
    ``ordinaryObj,
    ``coordinateIso,
    ``coordinates,
    ``coordinateNatIso,
    ``coordinateEquivalence,
    ``coordinateEquivalence_functor,
    ``ordinaryPresheaf,
    ``ordinaryPresheafEquivalence,
    ``ordinaryPresheafEquivalence_functor,
    ``objectComparison,
    ``liftedComparison,
    ``restrictedHomFullyFaithful,
    ``exists_iso_restrictedHom]
