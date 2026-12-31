module

import HigherToposTheory

open HigherToposTheory

universe u

example : List Lean.Name :=
  [``HigherToposTheory.kanProductPointSliceIso_hom,
    ``HigherToposTheory.kanProductPointSliceOverIso,
    ``HigherToposTheory.kanProductPointSliceLimitFan,
    ``HigherToposTheory.isLimit_kanProductPointSliceLimitFan,
    ``HigherToposTheory.kanProductPointSliceIso_hom_app,
    ``HigherToposTheory.kanProductPointSliceIso,
    ``HigherToposTheory.kanProductPointSliceEquiv,
    ``HigherToposTheory.kanProductPointSliceComparison_projection,
    ``HigherToposTheory.kanProductPointSliceComparison_leg,
    ``HigherToposTheory.kanProductPointSliceLeg,
    ``HigherToposTheory.kanProductPointSliceRestriction]

example (A : Unit → KanCat.{u}) :
    CategoryTheory.Limits.IsLimit (kanProductPointSliceLimitFan A) :=
  isLimit_kanProductPointSliceLimitFan A

example (A : Empty → KanCat.{u}) :
    CategoryTheory.Limits.IsLimit (kanProductPointSliceLimitFan A) :=
  isLimit_kanProductPointSliceLimitFan A