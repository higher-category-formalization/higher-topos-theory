module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``simplicialCover.mulLeft_homotopyIso_hom,
  ``simplicialCover.mulLeft_homotopyIso_inv,
  ``simplicialCover.mulLeft_liftHomotopy,
  ``simplicialCover.mulLeft_liftHomotopy_component,
  ``simplicialCover.mulLeft_liftHomotopy_chainComponent,
  ``coverChainComplexHomotopyIso,
  ``coverChainComplexMap_liftHomotopy,
  ``coverNormalizedChainComplexHomotopyIso,
  ``coverNormalizedChainComplexMap_liftHomotopy]
