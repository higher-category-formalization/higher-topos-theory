module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``spaceComponentsCocone,
    ``isColimit_spaceComponentsCocone,
    ``exists_component_lift_of_isIso_conePoint,
    ``exists_component_lift_of_isIso_spaceColimitFunctor]
