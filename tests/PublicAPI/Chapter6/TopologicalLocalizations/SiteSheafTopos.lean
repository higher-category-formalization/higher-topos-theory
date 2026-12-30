module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafTopos`
(HTT Proposition 6.2.2.7).
-/

open HigherToposTheory

example : List Lean.Name := [
  ``isSiteSheaf_colimitConeApex,
  ``isInfinityTopos_siteSheaves_of_isLeftExact,
  ``isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_isLeftExact]
