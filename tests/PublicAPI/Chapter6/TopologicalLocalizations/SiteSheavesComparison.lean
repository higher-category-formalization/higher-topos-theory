module

import HigherToposTheory

open HigherToposTheory

-- Sheafification inverts exactly the covering monomorphisms (HTT 6.2.2.16)
example : List Lean.Name :=
  [``HigherToposTheory.siteSheaves_eq_sheavesOnSite,
    ``HigherToposTheory.mem_invertedArrows_iff_mem_sieves]
