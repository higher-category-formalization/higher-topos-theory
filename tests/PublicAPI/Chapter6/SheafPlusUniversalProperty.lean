module

import HigherToposTheory

/-!
# Root-import public API check for `HigherToposTheory.Chapter6.SheafPlusUniversalProperty`
-/

open HigherToposTheory.CoveringSievePlus

example : List Lean.Name :=
  [``CoveringMonomorphisms,
   ``IsSheaf,
   ``isSheaf_iff_isLocal,
   ``maximalCoverSection,
   ``identityArrowSection,
   ``sieveValueCone,
   ``sieveValueCone_isLimit,
   ``plusUnit,
   ``plusUnitAt,
   ``plusUnit_precomposition_hasSimplicialHomotopyInverse]
