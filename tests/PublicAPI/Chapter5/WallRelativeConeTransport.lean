module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``wallRelativeConeMap, ``inr_wallRelativeConeMap, ``wallRelativeConeMap_homotopyEquivalences,
   ``wallRelativeConeHomotopyEquiv, ``wallRelativeConeHomotopyEquiv_hom]

example : List Lean.Name :=
  [``wallRelativeConeMapOfHomotopy, ``inr_wallRelativeConeMapOfHomotopy,
   ``inr_wallRelativeConeMapOfHomotopy_assoc, ``inlX_wallRelativeConeMapOfHomotopy,
   ``inlX_wallRelativeConeMapOfHomotopy_assoc, ``wallRelativeConeMapOfHomotopy_ofEq,
   ``quasiIso_wallRelativeConeMapOfHomotopy]
