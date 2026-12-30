module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsTComplete, ``bijective_homMk_comp_of_isIso_nativePrecomposition,
   ``ConnectivityAmbient.bijective_homMk_comp_of_isNConnective_top,
   ``ConnectivityAmbient.hypercompletion_eq_top_of_isTComplete,
   ``IsInfinityTopos.isNConnective_of_forall_bijective,
   ``IsInfinityTopos.isTComplete_iff_hypercompletion_eq_top]
