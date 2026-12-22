module

import HigherToposTheory.Chapter5.FilteredRepresentableColimitRetracts

/-!
Import regression test for HTT Lemma 5.4.3.3 and Proposition 5.4.3.4
(`FilteredRepresentableColimitRetracts`).
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.exists_smallColimitSubdiagram_of_filteredYoneda
  , ``HigherToposTheory.exists_smallColimitSubdiagram_of_filteredYoneda_small
  , ``HigherToposTheory.exists_retract_printedYoneda_of_filteredColimit
  , ``HigherToposTheory.exists_retract_printedYoneda_of_filteredColimit_small
  ]
