module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- CoherentProperGlobalSections (HTT Corollary 7.3.5.3, square form)
example : List Lean.Name := [
  ``isLeftAdjointableSquare_paste_strict,
  ``sheavesPostcompose_globalSections,
  ``compactOpenSheavesPostcompose_globalSections,
  ``isLeftAdjointableSquare_compactOpenGlobalSections,
  ``isLeftAdjointableSquare_sheafGlobalSections,
  ``GeometricMorphism.isLeftAdjointableSquare_sheafGlobalSections,
  ``exists_compactOpenLimit_of_small,
  ``isLeftAdjointableSquare_sheafGlobalSections_constantSheafFunctor,
  ``GeometricMorphism.isLeftAdjointableSquare_sheafGlobalSections_of_small]
