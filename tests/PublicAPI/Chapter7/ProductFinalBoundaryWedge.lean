module

import HigherToposTheory

-- ProductFinalBoundaryWedge: the wedge inside the final-object boundary (proof of HTT Lemma 7.3.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.categoricalEquivalences_homOfLE_sup_left,
    ``HigherToposTheory.categoricalEquivalences_homOfLE_prod,
    ``HigherToposTheory.vertexSubcomplex,
    ``HigherToposTheory.vertexSubcomplex_le_iff,
    ``HigherToposTheory.mem_vertexSubcomplex_zero_iff,
    ``HigherToposTheory.categoricalEquivalences_vertexSubcomplex_le,
    ``HigherToposTheory.productWedge,
    ``HigherToposTheory.productFinalBoundary_eq,
    ``HigherToposTheory.mem_finalObjectsSubcategory,
    ``HigherToposTheory.productWedge_le_productFinalBoundary,
    ``HigherToposTheory.categoricalEquivalences_productWedge_le_productFinalBoundary,
    ``HigherToposTheory.trivialKanFibrations_pre_productWedge_le_productFinalBoundary]
