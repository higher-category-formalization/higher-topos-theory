module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.TopologicalLocalizations.PlusProjectionYoneda`
(values of `π_*` in the plus construction, toward HTT Remark 6.2.2.15 and Proposition 6.2.2.7).
-/

open HigherToposTheory

example : List Lean.Name := [
  ``CoveringSievePlus.projectionCounitEdge,
  ``CoveringSievePlus.bijective_projectionCounit,
  ``CoveringSievePlus.projectionCounit_naturality,
  ``CoveringSievePlus.projectionValueEquiv,
  ``CoveringSievePlus.projectionValueEquiv_apply,
  ``CoveringSievePlus.projectionValueEquiv_naturality,
  ``CoveringSievePlus.projectionValueEquiv_kanRestriction,
  ``CoveringSievePlus.identityPlusVertex,
  ``CoveringSievePlus.projection_identityPlusVertex,
  ``CoveringSievePlus.source_identityPlusVertex,
  ``CoveringSievePlus.identityPlusCast,
  ``CoveringSievePlus.identitySourceCast,
  ``CoveringSievePlus.identityPlusYoneda,
  ``CoveringSievePlus.yonedaClass_identityPlusYoneda_comp,
  ``CoveringSievePlus.mapπ₀_projectionCounit_identityPlusVertex,
  ``CoveringSievePlus.pointLiftsAlong_of_factorization,
  ``CoveringSievePlus.plusUnitFactors_of_factorization]
