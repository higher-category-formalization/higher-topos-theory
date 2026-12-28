import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite

example : List Lean.Name :=
  [``hypercompleteSections, ``hypercompleteSections_pushforward, ``hypercompleteSections_inverseImage,
    ``hypercompleteShapeComparison, ``hypercompleteShapeComparison_isIso,
    ``etaleHypercompletion, ``ordinarySections, ``hypercompleteSections_eq_comp,
    ``boundedShapeToOrdinaryShape, ``comparison_comp_boundedShapeToOrdinaryShape,
    ``isIso_restrict_boundedShapeToOrdinaryShape, ``isIso_restrict_finitelyTruncated_boundedShapeToOrdinaryShape,
    ``boundedShapeRepresentablePresentation, ``exists_boundedShapePostnikovRefinement,
    ``boundedShapePostnikovRefinement,
    ``boundedShapePostnikovRefinement_top, ``boundedShapeProtruncation, ``boundedShapeProtruncationToOrdinaryShape,
    ``isIso_boundedShapeProtruncationToOrdinaryShape]
