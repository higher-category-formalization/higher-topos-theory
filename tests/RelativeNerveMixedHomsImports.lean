module

import HigherToposTheory.Chapter3.RelativeNerveMixedHoms

open HigherToposTheory.RelativeNerve

example : List Lean.Name := [
  ``mixedHomWeight_vertex,
  ``mixedHomPrefix_toFull,
  ``mixedHomPrefix_naturality,
  ``mixedHomPrefix_precomp,
  ``mixedHomPrefix_last,
  ``mixedHomPrefix_last_coherentWeight,
  ``mixedHomEvaluation_precomp,
  ``mixedHomEvaluation_restrict,
  ``mixedHomEvaluation_map,
  ``mixedHomEvaluation_reindex]
