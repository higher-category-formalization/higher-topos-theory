module

import HigherToposTheory

open HigherToposTheory

-- The adjoint functor theorem for presentable quasicategories (HTT Corollary 5.5.2.9)
example : List Lean.Name := [
  ``PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient,
  ``PresentableAdjointFunctor.exists_rightAdjoint_of_preservesSmallColimits_inAmbient,
  ``PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient,
  ``PresentableAdjointFunctor.exists_rightAdjoint_iff_pointOvercategory_final,
  ``PresentableAdjointFunctor.exists_leftAdjoint_iff_pointUndercategory_initial]
