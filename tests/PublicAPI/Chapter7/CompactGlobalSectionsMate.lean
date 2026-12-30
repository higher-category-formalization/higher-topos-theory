module

import HigherToposTheory

open HigherToposTheory

-- Global sections on a compact Hausdorff space and change of coefficients
open CompactGlobalSectionsMate in
example : List Lean.Name := [
  ``restrictionAdjunction,
  ``exists_pushPullTransform_restrictionAdjunction_app_eq_eqToHom,
  ``isLeftAdjointable_of_restrictions,
  ``bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan,
  ``isKSheaf_comp_of_isLeftExact,
  ``kSheafPostcompose,
  ``mixedLeft,
  ``mixedRight,
  ``exists_pushPullTransform_mixedGlobalSections_eq_eqToHom,
  ``isLeftAdjointableSquare_mixedGlobalSections,
  ``isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff,
  ``isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_of_admitsSmallLimits,
  ``isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_geometricMorphism,
  ``isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_constantSheafFunctor,
  ``admitsSmallLimits_of_isInfinityTopos]

-- Both global-sections squares are available from the root with both namespaces open.
open CompactGlobalSectionsMate in
example : List Lean.Name := [
  ``isLeftAdjointableSquare_sheafGlobalSections,
  ``isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff,
  ``isLeftAdjointableSquare_sheafGlobalSections_constantSheafFunctor,
  ``isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_constantSheafFunctor]
