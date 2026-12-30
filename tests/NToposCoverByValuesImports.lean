module

import HigherToposTheory.Chapter6.NToposCoverByValues

/-! The module `HigherToposTheory.Chapter6.NToposCoverByValues` alone exposes its results, together
with the coproduct-diagram and induction API that their statements use. -/

open HigherToposTheory

example : List Lean.Name :=
  [``SiteSheaves.exists_isEffectiveEpimorphism_of_coproduct,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_coproduct,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject, ``IsCoproductDiagram,
    ``colimitConeLeg, ``discreteVertex]
