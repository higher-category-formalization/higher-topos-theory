module

import HigherToposTheory.Chapter4.KappaSmallColimits

/-!
Import regression test: `HigherToposTheory.Chapter4.KappaSmallColimits` exports the
finite-dimensional cases of HTT Propositions 4.4.2.6 and 4.4.2.7 and their predicates.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.AdmitsKappaSmallCoproducts
  , ``HigherToposTheory.PreservesKappaSmallCoproducts
  , ``HigherToposTheory.isInitialNerveDiscretePEmpty
  , ``HigherToposTheory.hasInitialObject_of_admitsKappaSmallCoproducts
  , ``HigherToposTheory.preservesInitialObjects_of_preservesKappaSmallCoproducts
  , ``HigherToposTheory.admitsFiniteColimits_of_admitsKappaSmallCoproducts
  , ``HigherToposTheory.exists_isColimitDiagram_sigma_of_admitsKappaSmallCoproducts
  , ``HigherToposTheory.isColimitDiagram_postcomp_sigma_of_preservesKappaSmallCoproducts
  , ``HigherToposTheory.exists_isColimitDiagram_of_admitsKappaSmallCoproducts_of_hasDimensionLT
  , ``HigherToposTheory.isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts_of_hasDimensionLT
  , ``HigherToposTheory.isKappaClosed_aleph0_of_admitsKappaSmallCoproducts
  ]
