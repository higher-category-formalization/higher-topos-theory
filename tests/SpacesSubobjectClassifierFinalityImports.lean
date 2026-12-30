module

import HigherToposTheory

/-!
Import regression test for `HigherToposTheory.Chapter6.SpacesSubobjectClassifierFinality` and
`HigherToposTheory.Chapter6.SpacesEdgeHomotopy` (HTT Example 6.1.6.2). This file is itself a
module, so it sees only what the root import exports. It checks that the public results of the
two modules resolve through the root import.
-/

namespace SpacesSubobjectClassifierFinalityImportTests

example : List Lean.Name :=
  [ ``HigherToposTheory.isSubobjectClassifier_spaces
  , ``HigherToposTheory.isHFinal_spacesTrueVertex
  , ``HigherToposTheory.isHomotopyTruncated_zero_monomorphismFiber
  , ``HigherToposTheory.isEquivalenceEdge_spacesEdge_iff
  , ``HigherToposTheory.mapπ₀_eq_of_homMk_spacesEdge_eq ]

end SpacesSubobjectClassifierFinalityImportTests
