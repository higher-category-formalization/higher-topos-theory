import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``SieveFactorization.totalCompose_cofinal,
  ``SieveFactorization.limit_restrict_iff,
  ``SieveFactorization.liftedConeMap,
  ``SieveFactorization.liftedConeMap_comp,
  ``SieveFactorization.liftedConeMap_limit_iff,

  ``SieveFactorization.lifted_limit_restrict_iff,
  ``SieveFactorization.lifted_inclusion_limit_iff,
  ``SieveFactorization.lifted_probeDiagram,
  ``WielandProfiniteSite.orbitProbeCone_limit_iff_total]
