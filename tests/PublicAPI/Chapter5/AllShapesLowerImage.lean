module

import HigherToposTheory

open HigherToposTheory.AllShapes

example : List Lean.Name := [
  ``lowerImage,
  ``mem_lowerImage,
  ``lowerImage_principal,
  ``lowerImage_id,
  ``lowerImage_comp,
  ``lowerImage_sSup,
  ``lowerSetCompletionMap,
  ``lowerSetCompletionMap_preserves,
  ``lowerSetCompletionMap_id,
  ``lowerSetCompletionMap_comp,
  ``lowerSetUnit_naturality,
  ``lowerSetUnit_naturality_assoc]
