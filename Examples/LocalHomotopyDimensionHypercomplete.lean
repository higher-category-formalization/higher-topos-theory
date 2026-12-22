module

import Examples.PresheafHomotopyDimension
import all Examples.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.PresheavesHypercomplete

/-!
# Presheaf ∞-topoi are hypercomplete

Presheaves on a small ∞-category are locally of homotopy dimension at most `0` (HTT Example
7.2.1.9), so they form a hypercomplete ∞-topos by HTT Corollary 7.2.1.12
(`hypercompletion_presheaves_eq_top`). We apply this to the partially ordered set `a ← x → b`. The
homotopy dimension of `P(a ← x → b)` is not at most `0`, so the condition on the generators does not
imply the condition on the final object with the same bound.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheoryExamples.PresheafHomotopyDimension
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheoryExamples.LocalHomotopyDimensionHypercomplete

/-- Presheaves on `a ← x → b` form a hypercomplete ∞-topos whose homotopy dimension is not at most
`0`. -/
example : hypercompletion (presheaves span) = ⊤ ∧
    ∃ t, IsFinal (presheaves span) t ∧ ¬ HasHomotopyDimensionLE (presheaves span) t 0 :=
  have ⟨t, ht⟩ := exists_isFinal_presheaves span
  ⟨hypercompletion_presheaves_eq_top span, t, ht, not_hasHomotopyDimensionLE_zero_span ht⟩

end HigherToposTheoryExamples.LocalHomotopyDimensionHypercomplete
