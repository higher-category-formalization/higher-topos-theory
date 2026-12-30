module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- FiniteLimitCategorySmallColimits (HTT Lemma 6.3.4.4)
example : List Lean.Name :=
  [``HigherToposTheory.FiniteLimitColimit.catInfinityLex_admitsSmallColimits,
    ``HigherToposTheory.FiniteLimitColimit.catInfinityLex_admitsSmallColimits_of_catInfinity]

example : PresheafAmbient.AdmitsSmallColimits.{0, 1}
    (LeftExactInfinityCategories.catInfinityLex.{0} : SSet.{1}) :=
  FiniteLimitColimit.catInfinityLex_admitsSmallColimits
