module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- CatInfinityLexFactorization (maps into Cat∞ˡᵉˣ, HTT Definition 6.3.4.3)
example : List Lean.Name :=
  [``HigherToposTheory.FiniteLimitColimit.factorsThrough_catInfinityLex_iff,
    ``HigherToposTheory.FiniteLimitColimit.preservesFiniteLimitDiagrams_edgeFunctor_iff]
