module

import HigherToposTheory.Chapter5.AccessibleCompactEmbedding

/-! Narrow public-import boundary check for `HigherToposTheory.Chapter5.AccessibleCompactEmbedding`
(HTT Proposition 5.4.2.15). -/

open HigherToposTheory.AccessibleCompactEmbedding

namespace AccessibleCompactEmbeddingImportsTest

/-- Exhaustive inventory of public declarations exported by
`HigherToposTheory.Chapter5.AccessibleCompactEmbedding`. -/
def exportedDeclarations : List Lean.Name :=
  [ ``PreservesKappaCompactObjects,
    ``IsIndKappaAccessible,
    ``IsIndKappaAccessible.hasSmallKappaFilteredColimits,
    ``IsIndKappaAccessible.isIdempotentComplete,
    ``indYonedaToCompact,
    ``indYonedaToCompact_ι,
    ``indYonedaToCompact_ι_assoc,
    ``isIdempotentCompletion_indYonedaToCompact,
    ``isEssentiallySmallQuasicategory_kappaCompactObjects_of_isIndKappaAccessible,
    ``categoricalEquivalences_indYonedaToCompact_of_isIdempotentComplete,
    ``IsIndKappaAccessible.isKappaAccessibleQuasicategory,
    ``AccKappaObject,
    ``accKappaHom,
    ``mem_accKappaHom_zero,
    ``kanComplex_accKappaHom,
    ``accKappaEnrichedCategory,
    ``accKappaSimplicial,
    ``accKappa,
    ``quasicategory_accKappa,
    ``accKappaInclusionSimplicial,
    ``accKappaInclusion,
    ``compactObjectsFunctorSimplicial,
    ``compactObjectsFunctor,
    ``compactObjectsFunctorSimplicial_obj,
    ``isFullyFaithful_compactObjectsFunctorSimplicial,
    ``isFullyFaithful_compactObjectsFunctor,
    ``exists_categoricalEquivalence_kappaCompactObjects_iff,
    ``mem_essImage_compactObjectsFunctor_iff ]

end AccessibleCompactEmbeddingImportsTest
