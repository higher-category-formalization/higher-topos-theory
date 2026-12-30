module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafToposPlus`
(HTT Proposition 6.2.2.7 and Remark 6.2.2.15).
-/

open HigherToposTheory

example : List Lean.Name := [
  ``plusUnitAt_naturality,
  ``PlusInvertsCoveringMonos,
  ``plusFiller_of_plusInvertsCoveringMonos,
  ``isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable,
  ``isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable_of_plusInverts,
  ``plusInvertsCoveringMonos_of_isEquivalenceEdge,
  ``isMonomorphism_plus_map_coveringEdge,
  ``PlusUnitFactors,
  ``plusFiller_of_plusUnitFactors,
  ``plusFiller_iff_plusUnitFactors,
  ``isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable_of_factors]
