module

import HigherToposTheory

/-!
Root exposure check for
`HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization`
(HTT Proposition 6.2.2.7).
-/

open HigherToposTheory

example : List Lean.Name := [
  ``sphereBaseChange_of_mem_coveringMonos,
  ``isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves,
  ``isTopologicalReflectiveSubcategory_siteSheaves,
  ``isInfinityTopos_siteSheaves]
