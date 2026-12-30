module

import HigherToposTheory

open HigherToposTheory

-- HomotopyGroupMaps
example : List Lean.Name :=
  [``exists_arrowCone_of_endpointCones, ``arrowVertexOfEdge, ``arrowSliceSquares,
    ``arrowSliceSquare, ``homMk_arrowSliceSquare_naturality, ``arrowConeSquare,
    ``existsUnique_truncationMap, ``truncationMap, ``homMk_arrowConeSquare_eq,
    ``identityArrowSquare, ``constantPoint_comp_arrowConeSquare, ``exists_arrowCone,
    ``arrowConeSquareClass, ``arrowConeSquareClass_eq, ``cotensorComponentsMap,
    ``cotensorComponentsMap_comp, ``eq_cotensorComponentsMap,
    ``IsConstantConeMorphism.homMk_constantPoint_eq, ``cotensorComponentsMap_basePoint,
    ``IsInfinityTopos.exists_sphereHomotopyGroupMap]
