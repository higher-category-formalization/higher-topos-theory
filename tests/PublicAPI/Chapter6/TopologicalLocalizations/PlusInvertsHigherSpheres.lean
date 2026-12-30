module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.TopologicalLocalizations.PlusInvertsHigherSpheres`
(the higher sphere arrows of HTT Proposition 6.2.2.7 from their base changes).
-/

open HigherToposTheory

example : List Lean.Name := [
  ``IsPullbackSquare.isIso_homMk_left_of_isIso_right,
  ``IsSquareWithSides.map,
  ``SphereBaseChange,
  ``isIso_plus_map_sphereLiftArrow_of_sphereBaseChange,
  ``plusInvertsHigherSpheres_of_sphereBaseChange,
  ``isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_sphereBaseChange]
