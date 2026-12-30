module

import HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.EnrichedModel.isCardinalPresentable_ssetChangeBaseLift
  , ``HigherToposTheory.EnrichedModel.mem_essImage_ssetChangeBaseLift_of_isCardinalPresentable
  , ``HigherToposTheory.EnrichedModel.exists_smallPresentable_trivialGenerators_kanEnrichedCat
  , ``HigherToposTheory.EnrichedModel.exists_small_stabilityCardinal_kanEnrichedCat
  ]
