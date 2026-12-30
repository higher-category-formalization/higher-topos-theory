module

import HigherToposTheory

open HigherToposTheory

-- HTT Remark 5.2.3.6: the converse to Proposition 5.2.3.5 for presentable quasicategories
example : List Lean.Name := [
  ``AdjointPreservationConverse.exists_rightAdjoint_of_preservesSmallColimits_inAmbient,
  ``AdjointPreservationConverse.exists_leftAdjoint_of_isAccessibleFunctor_of_preservesSmallLimits_inAmbient,
  ``AdjointPreservationConverse.exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_inAmbient,
  ``AdjointPreservationConverse.adjointPreservation_converse_inAmbient,
  ``AdjointPreservationConverse.exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_of_isIndAccessible,
  ``AdjointPreservationConverse.adjointPreservation_converse_of_isIndAccessible]
