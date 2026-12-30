module

import HigherToposTheory

open HigherToposTheory.CellLikeBaseChange

example : List Lean.Name := [
  ``isProperGeometricMorphism_of_isPullbackSquare_cellLike,
  ``isIso_unit_app_inverseImage_of_isPullbackSquare,
  ``isToposCellLike_of_isPullbackSquare_of_essSurj,
  ``essSurj_mapHomotopyCategory_inverseImage_of_fullyFaithful,
  ``isToposCellLike_of_isPullbackSquare_of_fullyFaithful,
  ``postcomposeGeometricMorphism,
  ``areHomotopic_ihom_map,
  ``hasFullyFaithfulInverseImage_postcompose,
  ``isToposCellLike_of_isPullbackSquare_of_factorization,
  ``TopPullback,
  ``topPullbackSnd,
  ``topPullbackFst,
  ``isProperMap_topPullbackSnd,
  ``topPullbackSndFiberHomeomorph,
  ``IsToposCellLikeMap.pullback_of_finiteDim
]
