module

import HigherToposTheory

open HigherToposTheory

-- Heights of scheme points under étale maps and finite-height closure deletion
example : List Lean.Name := [
  ``NisnevichEtalePointHeight.quasiFinite_of_etale,
  ``NisnevichEtalePointHeight.locallyQuasiFinite_of_etale,
  ``NisnevichEtalePointHeight.strictMono_of_locallyQuasiFinite,
  ``NisnevichEtalePointHeight.exists_lt_of_generalizingMap,
  ``NisnevichEtalePointHeight.coheight_eq_of_generalizingMap,
  ``NisnevichEtalePointHeight.coheight_eq_of_flat_of_locallyQuasiFinite,
  ``NisnevichEtalePointHeight.coheight_eq_of_etale,
  ``NisnevichEtalePointHeight.ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite,
  ``NisnevichEtalePointHeight.ringKrullDim_stalk_eq_of_etale,
  ``NisnevichEtalePointHeight.height_eq_height_comap_of_flat_of_quasiFinite,
  ``NisnevichEtalePointHeight.height_eq_height_comap_of_etale,
  ``NisnevichEtalePointHeight.notMem_closure_of_coheight,
  ``NisnevichEtalePointHeight.mem_compl_iUnion_closure_of_coheight,
  ``NisnevichEtalePointHeight.preimage_compl_iUnion_closure,
  ``NisnevichEtalePointHeight.etale_height_shrink]
