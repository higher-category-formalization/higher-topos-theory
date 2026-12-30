import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``SieveFactorization.compose,
  ``SieveFactorization.identityFactor,
  ``SieveFactorization.identityUnit,
  ``SieveFactorization.compositionCounit,
  ``SieveFactorization.identityFactorAdj,
  ``SieveFactorization.Total,
  ``SieveFactorization.totalCompose,
  ``SieveFactorization.totalIdentity,
  ``SieveFactorization.totalAdj,
  ``SieveFactorization.totalCompose_obj_hom,
  ``SieveFactorization.totalCompose_map_left,
  ``SieveFactorization.totalProj,
  ``SieveFactorization.totalCompose_proj,
  ``SieveFactorization.counit_probe,
  ``SieveFactorization.counit_middle,
  ``SieveFactorization.totalCounit_middle,
  ``SieveFactorization.totalCounit_probe,
  ``SieveFactorization.totalSectionIso,
  ``SieveFactorization.totalInclusion,
  ``SieveFactorization.eligibleInclusion,
  ``SieveFactorization.totalCompose_inclusion]
