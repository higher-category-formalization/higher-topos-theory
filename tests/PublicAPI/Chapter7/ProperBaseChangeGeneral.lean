module

import HigherToposTheory

/-!
# Root Public API export check for `HigherToposTheory.Chapter7.ProperBaseChangeGeneral`
-/

open HigherToposTheory.ProperBaseChangeGeneral

example : List Lean.Name :=
  [ ``t35Space_of_locallyCompact_t2
  , ``isPullback_topCat_data
  , ``exists_isPullbackSquare_sheafDirectImage_of_t35Space_small
  , ``exists_isPullbackSquare_sheafDirectImage_small
  , ``isLeftAdjointableSquare_sheafDirectImage_of_t35Space_small
  , ``isLeftAdjointableSquare_sheafDirectImage_of_isPullback_t35Space_small
  , ``isLeftAdjointableSquare_sheafDirectImage_properBaseChange_small
  , ``isLeftAdjointableSquare_sheafDirectImage_of_isPullback_small
  , ``isLeftAdjointableSquare_sheafDirectImage_properBaseChange
  , ``isLeftAdjointableSquare_sheafDirectImage_of_isPullback
  , ``isLeftAdjointableSquare_sheafDirectImage_of_isUniversallyClosed
  , ``isLeftAdjointableSquare_sheafDirectImage_pullbackSubtype
  ]
