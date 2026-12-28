module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismMarkedClassTransport

/-! Bundle the native marked paths and their whole-simplex identifications
before transporting the local class. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

universe u

noncomputable section

private structure PrismMarkedClassTransportData {U V B C : SSet.{u}}
    (m : U ⟶ V) (A₀ : V ⟶ B) (A₁ : V ⟶ C) (ρ : B ⟶ C) where
  aug : A₀ ≫ ρ = A₁
  x : U _⦋0⦌
  y : U _⦋0⦌
  y' : U _⦋0⦌
  globalPoint : V _⦋0⦌
  c₀ : B _⦋0⦌
  c₁ : C _⦋0⦌
  move : Edge x y
  specifiedMove : Edge x y'
  moveEndpoint : y = y'
  moveSimplex : move.edge = specifiedMove.edge
  lowerComparison : Edge ((m ≫ A₀).app (op ⦋0⦌) x) c₀
  upperNativeComparison : Edge ((m ≫ A₁).app (op ⦋0⦌) y) (ρ.app (op ⦋0⦌) c₀)
  upperComparison : Edge ((m ≫ A₁).app (op ⦋0⦌) y') c₁
  upperComparisonSimplex : upperNativeComparison.edge = upperComparison.edge
  coefficientPoint : ρ.app (op ⦋0⦌) c₀ = c₁
  anchorStrict : Edge c₀ (A₀.app (op ⦋0⦌) globalPoint)
  refinedStrict : Edge c₁ (A₁.app (op ⦋0⦌) globalPoint)
  lowerNativeComparison : Edge ((m ≫ A₁).app (op ⦋0⦌) x) (ρ.app (op ⦋0⦌) c₀)
  anchorNativeStrict : Edge (ρ.app (op ⦋0⦌) c₀) (A₁.app (op ⦋0⦌) globalPoint)
  refinedNativeStrict : Edge (ρ.app (op ⦋0⦌) c₀) (A₁.app (op ⦋0⦌) globalPoint)
  lowerComparisonSimplex : lowerNativeComparison.edge = (lowerComparison.map ρ).edge
  anchorStrictSimplex : anchorNativeStrict.edge = (anchorStrict.map ρ).edge
  refinedStrictSimplex : refinedNativeStrict.edge = refinedStrict.edge
private abbrev PrismMarkedNativeClass
    {U V B C : SSet.{u}} {m : U ⟶ V} {A₀ : V ⟶ B} {A₁ : V ⟶ C} {ρ : B ⟶ C}
    (D : PrismMarkedClassTransportData m A₀ A₁ ρ) :=
  homMk ((D.move.map m).map A₁) ≫ (homMk D.upperNativeComparison ≫ homMk D.refinedNativeStrict) =
    homMk D.lowerNativeComparison ≫ homMk D.anchorNativeStrict

private theorem prismMarkedClassTransportData_equation
    {U V B C : SSet.{u}} {m : U ⟶ V} {A₀ : V ⟶ B} {A₁ : V ⟶ C} {ρ : B ⟶ C}
    (D : PrismMarkedClassTransportData m A₀ A₁ ρ) (h : PrismMarkedNativeClass D) :
    (mapHomotopyCategory (A₀ ≫ ρ)).map (homMk (D.specifiedMove.map m)) ≫
      (homMk (D.upperComparison.ofEq (congrArg (fun f => (m ≫ f).app (op ⦋0⦌) D.y') D.aug.symm) rfl) ≫
        homMk (D.refinedStrict.ofEq rfl (congrArg (fun f => f.app (op ⦋0⦌) D.globalPoint) D.aug.symm))) =
      (mapHomotopyCategory ρ).map (homMk D.lowerComparison ≫ homMk D.anchorStrict) :=
  prismMarkedLocalClass_transport m A₀ A₁ ρ D.aug D.move D.specifiedMove D.moveEndpoint D.moveSimplex
    D.lowerComparison D.upperNativeComparison D.upperComparison D.upperComparisonSimplex D.coefficientPoint
    D.anchorStrict D.refinedStrict D.lowerNativeComparison D.anchorNativeStrict D.refinedNativeStrict
    D.lowerComparisonSimplex D.anchorStrictSimplex D.refinedStrictSimplex h

end

end HigherToposTheory.HoyoisEquivalenceRecognition
