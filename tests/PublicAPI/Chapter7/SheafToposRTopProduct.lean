module

import HigherToposTheory

-- SheafToposRTopProduct: HTT Theorem 7.3.3.9 literal product diagram in RTop
example : List Lean.Name :=
  [``HigherToposTheory.SheafToposProducts.rTopSimplicialObj,
    ``HigherToposTheory.SheafToposProducts.rTopSimplicialHom,
    ``HigherToposTheory.SheafToposProducts.RTopBinaryIndex,
    ``HigherToposTheory.SheafToposProducts.sheafToposRTopDiagram,
    ``HigherToposTheory.SheafToposProducts.sheafToposRTopOrdinaryCone,
    ``HigherToposTheory.SheafToposProducts.sheafToposRTopProductCone,
    ``HigherToposTheory.SheafToposProducts.isProductDiagram_sheafToposRTopProductCone,
    ``HigherToposTheory.SheafToposProducts.sheafToposRTopProductCone_point,
    ``HigherToposTheory.SheafToposProducts.sheafToposRTopProductCone_diagram_vertices]
