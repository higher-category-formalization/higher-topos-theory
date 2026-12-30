module

import HigherToposTheory.Chapter5.PresentableFibrationClassifiers

/-!
Import regression test for `HigherToposTheory.Chapter5.PresentableFibrationClassifiers` (HTT
Proposition 5.5.3.3). The definitions unfold for importing modules, and the pullback of a
presentable fibration along a map of bases is again classified by a functor to `Pr^L`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PresentableFibrations

universe u v

example {X S : SSet.{v}} (p : X ⟶ S) (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) :
    ClassifiesCocartesianFibration p χ ↔ IsCocartesianFibration p ∧
      ClassifiesCartesianFibration (S := S.op) (opFunctor.map p)
        (opFunctor.map (χ ≫ catInfinityOpposite) ≫ catInfinity.oppositeIso.hom) :=
  Iff.rfl

example {X S T : SSet.{u + 1}} {p : X ⟶ S} (f : T ⟶ S)
    {χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj S ⟶ largeCatInfinity.{u}}
    {χ' : (SSet.uliftFunctor.{u + 2, u + 1}).obj T ⟶ largeCatInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration p χ)
    (hχ' : ClassifiesCocartesianFibration (pullback.snd p f) χ')
    (h : FactorsThroughSubcategory χ prL.{u}) : FactorsThroughSubcategory χ' prL.{u} :=
  hχ'.isPresentableFibration_iff_factorsThrough_prL.1
    (.of_isPullback (IsPullback.of_hasPullback p f)
      (hχ.isPresentableFibration_iff_factorsThrough_prL.2 h))
