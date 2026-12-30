module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitFactorization`
(HTT Remark 6.2.2.15, toward HTT Proposition 6.2.2.7).
-/

open HigherToposTheory

example : List Lean.Name := [
  ``CoveringSievePlus.coverFiber,
  ``CoveringSievePlus.factorization_coverFiber,
  ``CoveringSievePlus.plusUnitFactors,
  ``CoveringSievePlus.plusFiller,
  ``CoveringSievePlus.isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_exists_plusStable]
