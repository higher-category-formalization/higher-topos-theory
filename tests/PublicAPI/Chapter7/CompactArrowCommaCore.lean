module

import HigherToposTheory

open CategoryTheory Limits SSet
open HigherToposTheory
open scoped Simplicial

universe u

noncomputable example {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F U : Y _⦋0⦌) :
    pullback (compactArrowCommaCoreBase F) (SSet.const (X := Δ[0]) U) ≅
      (equivalenceCore (pullback (compactArrowPointCommaBase Y F)
        (SSet.const (X := Δ[0]) U)) : SSet.{u + 1}) :=
  compactArrowCommaCoreFiberIso hY F U

example : List Lean.Name := [
  ``HigherToposTheory.isRightFibration_compactArrowCommaCoreBase,
  ``HigherToposTheory.exists_compactArrowCommaCoreClassifierPullbackIso
]
