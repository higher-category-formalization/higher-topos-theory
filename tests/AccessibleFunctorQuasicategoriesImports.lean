module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.FunctorAccessibility

example : List Lean.Name :=
  [``exists_sharpCardinalForShape,
   ``joinCommaCone_base,
   ``joinCommaCone_tip,
   ``fiberIso_hom_fst,
   ``diagramArrowCommaIsoSections_evaluation,
   ``categoricalEquivalences_joinDiagramCommaToSections,
   ``joinDiagramCommaEval_arrowComparison,
   ``joinDiagramCommaEval_cone,
   ``joinDiagramCommaEval_source,
   ``filtered_joinDiagramComma_and_colimit,
   ``isKappaCompactObject_generatorDiagram,
   ``filtered_sections_and_cofinal_evaluation,
   ``isKappaCompact_diagramPoint_of_vertexwise]
