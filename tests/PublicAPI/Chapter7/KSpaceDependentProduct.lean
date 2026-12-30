module

import HigherToposTheory

open CategoryTheory HigherToposTheory

-- Right adjoint to base change of k-spaces over a weakly Hausdorff base
example : List Lean.Name := [
  ``KSpaceDependentProduct.kFunctionHomEquiv,
  ``KSpaceDependentProduct.kFunctionAdj,
  ``KSpaceDependentProduct.closedSubtypeK,
  ``KSpaceDependentProduct.openSubtypeK,
  ``KSpaceDependentProduct.partialK,
  ``KSpaceDependentProduct.domain_closed,
  ``KSpaceDependentProduct.closedConeIsLimit,
  ``KSpaceDependentProduct.kPBConeIsLimit,
  ``KSpaceDependentProduct.closedBaseChangeIso,
  ``KSpaceDependentProduct.pullbackProdIso,
  ``KSpaceDependentProduct.piFunctor,
  ``KSpaceDependentProduct.piHomEquiv,
  ``KSpaceDependentProduct.explicitPiAdj,
  ``KSpaceDependentProduct.explicitPiAdj_counit_apply,
  ``KSpaceDependentProduct.explicitPiAdj_unit_fn_in,
  ``KSpaceDependentProduct.explicitPiAdj_unit_fn_out,
  ``KSpaceDependentProduct.piAdj,
  ``KSpaceDependentProduct.isLeftAdjoint_pullback,
  ``KSpaceDependentProduct.preservesColimits_pullback]

-- The pullback instance on k-spaces is scoped: it is available after opening the namespace.
open scoped KSpaceDependentProduct in
example : Limits.HasPullbacks CompactlyGenerated.{0, 0} := inferInstance
