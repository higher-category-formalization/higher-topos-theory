module

import HigherToposTheory

open HigherToposTheory.SphereAttachment HigherToposTheory.WielandPowerAttachment

example : List Lean.Name := [
  ``singularHomologyZeroIso,
  ``singularHomologyZeroIso_hom,
  ``singularHomology_exact,
  ``singularHomology_universal,
  ``singularHomology_acyclic_of_isIso_nsmul,
  ``singularHomology_integral,
  ``singularHomology_integral_zero,
  ``nontrivial_localizationAway,
  ``singularHomology_localized_acyclic,
  ``singularHomology_rational_acyclic,
  ``singularHomology_modSelf,
  ``singularHomology_coprime_acyclic,
  ``isIso_homologyMap_zero_toSSet,
  ``quasiIso_chainComplexMap_toSSet_of_isIso_nsmul,
  ``quasiIso_singularChainComplexMap_of_isIso_nsmul,
  ``quasiIso_chainComplexMap_toSSet_module_of_isUnit,
  ``quasiIso_chainComplexMap_toSSet_localized,
  ``quasiIso_singularChainComplexMap_localized]
