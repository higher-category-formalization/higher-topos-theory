module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Fibrewise criteria for isomorphisms (Steps 4–5 of HTT Lemma 6.3.5.25)
example : List Lean.Name := [
  ``HigherToposTheory.isIso_homMk_pullback_comparison_of_leftExact,
  ``HigherToposTheory.isIso_homMk_of_fiber_equivalences_spaces,
  ``HigherToposTheory.isIso_homMk_limitPreservingFunctors_iff]
