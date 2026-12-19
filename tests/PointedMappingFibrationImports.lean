module

import HigherToposTheory.Chapter4.PointedMappingFibration

open HigherToposTheory

example : List Lean.Name := [
  ``mappingRightAdjunction,
  ``rightFibrations_mappingRightFibration,
  ``mappingRightSectionHomEquiv_naturality,
  ``mappingRightSectionIso_restriction,
  ``mappingRightFibrationFiberIso,
  ``rlp_monomorphisms_mappingRightSectionRestriction,
  ``pointedMappingIdentity_adjoint,
  ``pointedMappingYoneda_identity,
  ``rlp_monomorphisms_mappingRightSectionRestriction_strictKanCocone]
