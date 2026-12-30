module

import HigherToposTheory.Chapter6.LeftExactPresheafExtensions

/-!
The module on left exact extensions to presheaves alone gives its public names.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp_spaces,
    ``isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp_functorSpaces,
    ``IsInfinityTopos.isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp,
    ``isLeftExact_of_areHomotopic_of_finiteLimits]
