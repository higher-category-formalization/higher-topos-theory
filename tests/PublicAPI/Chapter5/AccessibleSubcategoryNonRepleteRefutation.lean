module

import HigherToposTheory

open HigherToposTheory

-- Non-replete refutation of literal HTT Proposition 5.4.7.10 (Hub #3700)
example : List Lean.Name :=
  [``NonRepleteIntersectionCounterexample.DuplicatedSet,
    ``NonRepleteIntersectionCounterexample.forgetToAsSmall,
    ``NonRepleteIntersectionCounterexample.tagInclusion,
    ``NonRepleteIntersectionCounterexample.duplicatedSetEquivAsSmall,
    ``NonRepleteIntersectionCounterexample.objOfHomotopy,
    ``NonRepleteIntersectionCounterexample.nonRepleteFamily,
    ``NonRepleteIntersectionCounterexample.isIndAccessible_nerve_duplicatedSet,
    ``NonRepleteIntersectionCounterexample.isIndAccessibleSubcategory_nonRepleteFamily,
    ``NonRepleteIntersectionCounterexample.not_isIndAccessibleSubcategory_nonRepleteFamily_iInter,
    ``exists_nonReplete_isIndAccessibleSubcategory_not_iInter]
