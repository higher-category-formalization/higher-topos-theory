module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- The presheaf `F₀` of limits over pulled-back sieves (HTT Remark 6.2.2.15)
example : List Lean.Name := [
  ``overHomotopyFunctor_map_left,
  ``homotopySieve,
  ``homotopySieve_mem,
  ``sievePullbackCovFunctor,
  ``sievePullbackCovFunctor_comp_forget,
  ``nerveMap_sievePullbackCovFunctor_forget,
  ``sievePullbackSection,
  ``sievePullbackSection_covForget,
  ``chosenCover_sievePullbackSection,
  ``covForget_sievePullbackSection,
  ``sigma_coverObjectSieve_sievePullbackSection,
  ``sieveLimitFunctor,
  ``sieveLimitPresheaf,
  ``sieveRestrictionDiagram,
  ``IsSieveLimit,
  ``isSieveLimit_sieveLimitPresheaf,
  ``chaoticInfinityGrothendieckTopology,
  ``sieveLimitPresheafOfSieve,
  ``isSieveLimit_sieveLimitPresheafOfSieve,
  ``CoveringSievePlus.restrict_comp_restrict,
  ``sieveLimitToPlusHomotopy,
  ``sieveLimitToPlus,
  ``uliftCylinder,
  ``ι₀_uliftCylinder,
  ``ι₁_uliftCylinder,
  ``uliftCylinder_comp,
  ``uliftCylinder_fst,
  ``restrictCylinderUncurried,
  ``restrictHomotopy,
  ``restrictHomotopy_whiskerLeft_of_comp_eq_fst,
  ``sieveComparisonSieve,
  ``sieveComparisonFunctor,
  ``sieveComparisonNerve,
  ``sieveComparisonHomotopy,
  ``sieveComparisonHomotopy_covForget,
  ``restrictToSieveLimit,
  ``restrictToSieveLimit_comp_sieveLimitToPlus]
