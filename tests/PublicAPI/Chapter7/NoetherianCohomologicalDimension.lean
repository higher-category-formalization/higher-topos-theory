module

import HigherToposTheory

-- NoetherianCohomologicalDimension (HTT Corollary 7.2.4.20)
example : List Lean.Name :=
  [``HigherToposTheory.NoetherianCohomologicalDimension.discreteObjectsCartesianMonoidal,
    ``HigherToposTheory.NoetherianCohomologicalDimension.discreteObjectsBraided,
    ``HigherToposTheory.NoetherianCohomologicalDimension.hasAbelianCohomologicalDimensionLE_iff_of_cartesianMonoidal,
    ``HigherToposTheory.NoetherianCohomologicalDimension.grothendieckVanishing_noetherianSpace_forall_monoidal,
    ``HigherToposTheory.NoetherianCohomologicalDimension.grothendieckVanishing_noetherianSpace,
    ``HigherToposTheory.NoetherianCohomologicalDimension.grothendieckVanishing_noetherianSpace_of_krullDim_le,
    ``HigherToposTheory.NoetherianCohomologicalDimension.grothendieckVanishing_noetherianSpace_subsingleton_cohomology,
    ``HigherToposTheory.NoetherianCohomologicalDimension.grothendieckVanishing_heytingSpace,
    ``HigherToposTheory.NoetherianCohomologicalDimension.not_hasAbelianCohomologicalDimensionLE_bot_of_point,
    ``HigherToposTheory.NoetherianCohomologicalDimension.not_hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace,
    ``HigherToposTheory.NoetherianCohomologicalDimension.hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace_iff_isEmpty,
    ``HigherToposTheory.NoetherianCohomologicalDimension.exact_zero_abelianCohomologicalDimension_primeSpectrum_of_isLocalRing,
    ``HigherToposTheory.HasHeytingDimLE.hasAbelianCohomologicalDimensionLE_sheavesOfSpace]
