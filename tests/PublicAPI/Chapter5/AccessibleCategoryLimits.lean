module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 5.4.7.3: small limits in `Acc` and their preservation by `Acc ⊆ Cat̂∞`
example : List Lean.Name := [
  ``isAccessibleFunctor_iff_isAccessibleFunctorInAmbient_succ,
  ``isAccessibleFunctor_of_categoricalEquivalence,
  ``isAccessibleFunctor_comp_iff_of_categoricalEquivalence_left,
  ``accessibility_pullback_of_categoricalFibration,
  ``isVertexEdgeDetermined_acc,
  ``mem_acc_oneSimplex_iff,
  ``isLimitDiagram_acc_of_detection,
  ``isAccessibleFunctor_into_pi_iff,
  ``exists_isLimitDiagram_acc_productCone,
  ``exists_preserved_smallProduct_acc,
  ``admitsSmallProducts_acc,
  ``preservesSmallProducts_acc_ι,
  ``isIso_acc_edge_of_categoricalEquivalence,
  ``exists_preserved_pullback_acc,
  ``admitsPullbacks_acc,
  ``preservesPullbacks_acc_ι,
  ``admitsSmallLimitsOfSize_acc,
  ``preservesSmallLimitsOfSize_acc_ι,
  ``acc_admitsSmallLimits_and_preserves]
