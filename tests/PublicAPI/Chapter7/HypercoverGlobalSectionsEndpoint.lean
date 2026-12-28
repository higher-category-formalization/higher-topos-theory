module

import HigherToposTheory

open HigherToposTheory.StrictHypercoverMapping HigherToposTheory.HoyoisLocalizedComparison

example : List Lean.Name :=
  [``hypercompleteVertex, ``namedGlobalSections, ``namedGlobalSections_inverseImage,
    ``augmentationValue_iso_globalSections, ``exists_globalSectionsEndpoint]
