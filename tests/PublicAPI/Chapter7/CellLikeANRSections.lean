module

import HigherToposTheory

-- Sections equivalences for proper maps of locally compact ANRs (HTT Proposition 7.3.6.6 (2) => (1))
example : List Lean.Name := [
  ``HigherToposTheory.CellLikeANRSections.IsNormedNeighborhoodRetract,
  ``HigherToposTheory.CellLikeANRSections.IsNormedNeighborhoodRetract.metrizableSpace,
  ``HigherToposTheory.CellLikeANRSections.IsNormedNeighborhoodRetract.openSubset,
  ``HigherToposTheory.CellLikeANRSections.isNormedNeighborhoodRetract_of_locallyCompact_anr,
  ``HigherToposTheory.CellLikeANRSections.IsOpenCover,
  ``HigherToposTheory.CellLikeANRSections.isFineHomotopyEquivalence_of_restrictsToHomotopyEquivalences,
  ``HigherToposTheory.CellLikeANRSections.homotopyEquivalenceSectionsEquivalence,
  ``HigherToposTheory.CellLikeANRSections.cellLike_tfae_of_openSubsetsHaveCWHomotopyType_and_restriction
]
