module

import HigherToposTheory

open HigherToposTheory.PresentableUniverseCore

example : List Lean.Name :=
  [``mem_essImage_of_small_coreHom, ``mem_essImage_of_mono, ``exists_mono_arrowIso_of_mem_essImage]
