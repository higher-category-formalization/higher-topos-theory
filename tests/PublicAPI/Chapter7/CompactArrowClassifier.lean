module

import HigherToposTheory

open HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``HigherToposTheory.descendsAlongEffectiveEpimorphisms_etaleLocallyConstantCompactArrows,
  ``HigherToposTheory.isCoproductStableArrowClass_etaleLocallyConstantCompactArrows,
  ``HigherToposTheory.exists_classifyingObject_etaleLocallyConstantCompactArrows
]

example {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) :
    DescendsAlongEffectiveEpimorphisms (etaleLocallyConstantCompactArrows Y) :=
  descendsAlongEffectiveEpimorphisms_etaleLocallyConstantCompactArrows hY

example {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) :
    IsCoproductStableArrowClass.{u + 1, u} (etaleLocallyConstantCompactArrows Y) :=
  isCoproductStableArrowClass_etaleLocallyConstantCompactArrows hY

example {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) :
    ∃ z : Y _⦋0⦌, IsClassifyingObject (etaleLocallyConstantCompactArrows Y) z :=
  exists_classifyingObject_etaleLocallyConstantCompactArrows hY
