module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``isKappaFiltered_pullback_overcategory_iff_isIndObject_restrict,
    ``isKappaFiltered_pullback_overcategory_iff_isIndObject,
    ``range_printedYonedaEmbedding_le_indObjects,
    ``existsUnique_yoneda_indObjects,
    ``isKappaRightExact_yoneda_indObjects,
    ``isColimitDiagram_yoneda_indObjects_of_lift,
    ``isColimitDiagram_yoneda_indObjects,
    ``IsKappaClosed.exists_colimitDiagram_yoneda_indObjects,
    ``isColimitDiagram_yoneda_indObjects_of_finite,
    ``IsIndObject.isLimitDiagram_printedPresheafMap,
    ``isKappaRightExact_iff_forall_isIndObject_restrict,
    ``isKappaRightExact_iff_exists_indObjects_restriction]
