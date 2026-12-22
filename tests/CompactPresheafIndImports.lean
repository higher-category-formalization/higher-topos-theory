module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``printedCompactPresheaves, ``mem_printedCompactPresheaves_vertex,
    ``exists_small_compactPrintedPresheaf_representatives,
    ``exists_small_equivalence_printedCompactPresheaves,
    ``exists_printedCompactPresheaf_presentation, ``printedCompactPresheaves_generate,
    ``printedCompactPresheafInd_equivalence, ``printedPresheafInd,
    ``isSmallKappaCompact_printedPresheaf_iff_isKappaCompactObject,
    ``mem_printedCompactPresheaves_vertex_iff_isKappaCompactObject,
    ``printedCompactPresheaves_eq_fullSubcategory_isKappaCompactObject]
