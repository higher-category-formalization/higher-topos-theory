module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- FiniteLimitCompletionFromRelations (HTT Lemma 6.3.4.2 for opposites at κ = ω)
example : List Lean.Name :=
  [``HigherToposTheory.FiniteLimitColimit.hasFiniteLimitCompletionsWithRelations,
    ``HigherToposTheory.FiniteLimitColimit.HasFiniteLimitCompletionsWithRelations]

example : FiniteLimitColimit.HasFiniteLimitCompletionsWithRelations.{0} :=
  FiniteLimitColimit.hasFiniteLimitCompletionsWithRelations
