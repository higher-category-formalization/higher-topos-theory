module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- InnerAnodyneSaturation
example : List Lean.Name := [
  ``innerAnodyneExtensions_eq_weakSaturation,
  ``isLeast_sourceWeaklySaturated_innerAnodyneExtensions,
  ``rlp_innerAnodyneExtensions]
