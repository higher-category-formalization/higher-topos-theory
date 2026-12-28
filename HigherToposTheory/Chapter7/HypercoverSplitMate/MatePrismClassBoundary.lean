module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismClassReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismEvaluatedPasting

/-! Collect the shared sides and specified boundary edges consumed by the
mate prism class equation. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

universe u

noncomputable section

private structure MatePrismClassBoundary {Y : SSet.{u}} (P Q R : KanPathSquare Y)
    {w u u' x : Y _⦋0⦌} (α₀ : Edge w u) (α₁ : Edge w u') (W₀ : Edge u x) (W₁ : Edge u' x) : Prop where
  shared₂ : P.f.edge = Q.f.edge
  shared₁ : Q.h.edge = R.h.edge
  constant₂ : P.g.edge = (Edge.id P.b).edge
  constant₁g : Q.g.edge = (Edge.id Q.b).edge
  constant₁k : Q.k.edge = (Edge.id Q.c).edge
  constant₀ : R.k.edge = (Edge.id R.c).edge
  diagonal₀ : P.h.edge = α₀.edge
  diagonal₁ : R.f.edge = α₁.edge
  lower : P.k.edge = W₀.edge
  upper : R.g.edge = W₁.edge

private theorem matePrismClassBoundary_equation {Y : SSet.{u}} [Y.KanComplex] {P Q R : KanPathSquare Y}
    {w u u' x : Y _⦋0⦌} {α₀ : Edge w u} {α₁ : Edge w u'} {W₀ : Edge u x} {W₁ : Edge u' x}
    (B : MatePrismClassBoundary P Q R α₀ α₁ W₀ W₁) :
    homMk α₀ ≫ homMk W₀ = homMk α₁ ≫ homMk W₁ :=
  matePrism_classReadback P Q R B.shared₂ B.shared₁ B.constant₂ B.constant₁g B.constant₁k B.constant₀
    α₀ α₁ W₀ W₁ B.diagonal₀ B.diagonal₁ B.lower B.upper

end

end HigherToposTheory.HoyoisEquivalenceRecognition
