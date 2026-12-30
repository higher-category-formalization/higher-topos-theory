module

import HigherToposTheory

open HigherToposTheory.EtaleLocallyConstantMaps

example : List Lean.Name :=
  [ ``rightMate
  , ``adj_homEquiv_symm_rightMate
  , ``map_rightMate_comp_counit
  , ``nonempty_natIso_of_areHomotopic
  , ``idGeomSpaces
  , ``spacesTensorCone
  , ``spacesTensor
  , ``spacesTensorRight
  , ``toposTensorRight
  , ``spacesExp
  , ``isQuasicategoryLeftAdjoint_spacesExp
  , ``toposExp
  , ``isQuasicategoryLeftAdjoint_toposExp
  , ``spacesExpAdj
  , ``toposExpAdj
  , ``tensorCompHomotopy
  , ``tensorCompHomotopy_isIso
  , ``tensorCompHomotopy_leftProjection
  , ``tensorCompHomotopy_rightProjection
  , ``tensorAlpha
  , ``expMate
  , ``isIso_expMate_of_retract
  , ``isIso_expMate_of_isCompactObject_of_finiteRealizations
  , ``HigherToposTheory.FilteredDiagonalBaseChange.functorOpIso
  , ``HigherToposTheory.FilteredDiagonalBaseChange.functorOpIso_naturality
  , ``HigherToposTheory.FilteredDiagonalBaseChange.functorOpIso_diagonalFunctor
  , ``exists_finiteDiagonalAdjunctions_with_isIso_mate
  , ``exists_cover_of_section
  , ``exists_etale_charts_of_expMate
  , ``isIso_expMate_of_finiteRealization
  , ``isIso_expMate_of_isCompactObject
  , ``exists_etale_charts_of_isCompactObject
  ]
