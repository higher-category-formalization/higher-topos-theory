module

import HigherToposTheory

open HigherToposTheory

-- HomotopyGroupMapLaws
example : List Lean.Name :=
  [``ArrowsOver.arrowMap, ``ArrowsOver.arrowMap_comp_ofSource,
    ``constArrow, ``constArrow_comp_arrowEndpoint, ``constArrow_app_eq_arrowVertexOfEdge_id,
    ``constOverId, ``idArrowOverId, ``ArrowsOver.arrowMap_idArrowOverId,
    ``homMk_idArrowOverId_naturality, ``isCartesianEdge_idArrowOverId,
    ``arrowConeSquareClass_id, ``cotensorComponentsMap_id,
    ``ArrowsOver.arrowMap_cotensorComponentsMap_id,
    ``bijective_comp_homMk_of_isCartesianEdge_stdSimplex,
    ``ArrowsOverTriangle, ``ArrowsOverTriangle.ofEdge₀₁, ``ArrowsOverTriangle.ofEdge₁₂,
    ``ArrowsOverTriangle.ofEdge₀₂, ``ArrowsOverTriangle.ofVertex₀, ``ArrowsOverTriangle.ofVertex₁,
    ``ArrowsOverTriangle.ofVertex₂, ``ArrowsOverTriangle.map₀₁, ``ArrowsOverTriangle.map₁₂,
    ``ArrowsOverTriangle.map₀₂, ``ArrowsOverTriangle.bijective_map_ofVertex₀,
    ``ArrowsOverTriangle.eq_of_comp_ofVertex₀,
    ``triangleFace, ``triangleVertexOfCompStruct, ``exists_triangleCone_of_edgeCones,
    ``arrowConeSquareClass_comp, ``cotensorComponentsMap_comp_law,
    ``ArrowsOver.arrowMap_cotensorComponentsMap_comp,
    ``SlicePullback.existsUnique_factorOverEdge, ``SlicePullback.factorOverEdge,
    ``SlicePullback.factorOverEdge_spec, ``SlicePullback.eq_factorOverEdge,
    ``cotensorComponentsPullbackMap, ``cotensorComponentsPullbackMap_spec,
    ``SlicePullback.idIso, ``cotensorComponentsPullbackMap_id,
    ``SlicePullback.compIso, ``SlicePullback.compIso_hom_spec,
    ``cotensorComponentsPullbackMap_comp, ``cotensorComponentsPullbackMap_basePoint,
    ``isIso_arrowMap_cotensorComponentsMap, ``isIso_cotensorComponentsPullbackMap,
    ``isCartesianEdge_of_homMk_eq_cotensorComponentsMap,
    ``isIso_source_of_homMk_eq_cotensorComponentsMap,
    ``IsInfinityTopos.exists_sphereHomotopyGroupIso_of_isIso]
