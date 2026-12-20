module

import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.FilteredBoundaryHorns
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.FilteredHFinal
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter5.RightExactInvariance

/-! Public names exposed by the chapter imports. -/

open HigherToposTheory

-- FilteredBoundaryHornsImports
example : List Lean.Name := [
  ``HigherToposTheory.isFiltered_iff_extend_boundaryToLastHorn,
  ``HigherToposTheory.isFiltered_of_extend_boundaryToLastHorn]

-- FilteredContractibleImports
example : List Lean.Name := [
  ``HigherToposTheory.IsFiltered.isWeaklyContractible,
  ``HigherToposTheory.IsKappaFiltered.isWeaklyContractible,
  ``HigherToposTheory.isWeaklyContractible_of_finite_factorization,
  ``HigherToposTheory.isWeaklyContractible_of_extend_simplicialRightCone]

-- FilteredHFinalImports
example : List Lean.Name := [
  ``HigherToposTheory.isKappaFiltered_of_isHFinal]

-- RightExactColimitsImports
example : List Lean.Name := [
  ``IsKappaRightExact.simplicialUndercategoryPostcomp,
  ``IsKappaRightExact.isInfinityColimit_postcomp,
  ``IsKappaRightExact.isColimitDiagram_postcomp,
  ``isKappaRightExact_of_preservesKappaSmallColimits]

-- RightExactInvarianceImports
example : List Lean.Name := [
  ``HigherToposTheory.isKappaRightExact_comp_iff_of_categoricalEquivalence,
  ``HigherToposTheory.isKappaRightExact_of_categoricalEquivalence,
  ``HigherToposTheory.IsKappaRightExact.of_functionSpaceIsoClass_eq,
  ``HigherToposTheory.isKappaRightExact_iff_of_functionSpaceIsoClass_eq,
  ``HigherToposTheory.quasicategoryIsofibrations_of_isRightFibration,
  ``HigherToposTheory.categoricalEquivalences_of_pullbackMap,
  ``IsKappaRightExact.of_functionSpaceIsoClass_eq]

-- PresheafSequentialColimitsImports
example : List Lean.Name := [
  ``functorFatUndercategorySectionIso,
  ``isColimitDiagram_functorSimplicialSet_iff,
  ``exists_colimitDiagram_functorSimplicialSet,
  ``exists_colimitDiagram_functorSpaces,
  ``isColimitDiagram_functorSpaces_iff,
  ``small_nerve_uliftNat,
  ``exists_sequentialColimit_presheavesWith,
  ``exists_sequentialColimit_presheaves]
