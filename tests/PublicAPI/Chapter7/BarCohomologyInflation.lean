module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- BarCohomologyInflation
example : List Lean.Name :=
  [``BarCohomologyInflation.barMapComponent,
    ``BarCohomologyInflation.barMapComponent_single,
    ``BarCohomologyInflation.barQuotientMap,
    ``BarCohomologyInflation.barQuotientMap_f,
    ``BarCohomologyInflation.barIsoStandard_single,
    ``BarCohomologyInflation.barAugmentation_single,
    ``BarCohomologyInflation.barQuotientMap_augmentation,
    ``BarCohomologyInflation.pullbackHomCochains,
    ``BarCohomologyInflation.pullbackHomCochains_f_apply,
    ``BarCohomologyInflation.inhomogeneousCochainsIso_natural,
    ``BarCohomologyInflation.barHomologyIso_natural]
