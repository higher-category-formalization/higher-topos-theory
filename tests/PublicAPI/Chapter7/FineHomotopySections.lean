module

import HigherToposTheory

-- Fine homotopy equivalences imply sections equivalences (HTT Proposition 7.3.6.6)
example : List Lean.Name := [
  ``HigherToposTheory.FineHomotopySections.IsFineHomotopyEquivalence,
  ``HigherToposTheory.FineHomotopySections.isProperMap_restrictPreimage,
  ``HigherToposTheory.FineHomotopySections.simplicialGeometricWeakEquivalences_pullbackSlicePrecomp_of_isFineHomotopyEquivalence,
  ``HigherToposTheory.FineHomotopySections.isSectionsEquivalence_of_isFineHomotopyEquivalence,
  ``HigherToposTheory.FineHomotopySections.homotopyEquivalenceSectionsEquivalence_of_fineHomotopyEquivalence
]
