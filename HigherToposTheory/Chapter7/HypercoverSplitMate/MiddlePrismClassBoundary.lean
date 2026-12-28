module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismClassReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismEvaluatedPasting

/-! The boundary data consumed by the middle prism class equation. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

universe u

noncomputable section

private structure MiddlePrismClassBoundary {Y : SSet.{u}} (P Q R : KanPathSquare Y)
    {c w u u' v : Y _⦋0⦌} (T₀ : Edge c u) (T₁ : Edge c v)
    (α₀ : Edge w u) (α₁ : Edge w u') (qR : Edge u' v) : Prop where
  shared₂ : P.f.edge = Q.f.edge
  shared₁ : Q.h.edge = R.h.edge
  constant₂ : P.h.edge = (Edge.id P.a).edge
  constant₁ : Q.k.edge = (Edge.id Q.c).edge
  constant₀ : R.f.edge = (Edge.id R.a).edge
  lower : P.k.edge = T₀.edge
  upper : R.g.edge = T₁.edge
  diagonal₀ : P.g.edge = α₀.edge
  diagonal₁ : Q.g.edge = α₁.edge
  sourceMove : R.k.edge = qR.edge

private theorem middlePrismClassBoundary_equation {Y : SSet.{u}} [Y.KanComplex] {P Q R : KanPathSquare Y}
    {c w u u' v : Y _⦋0⦌} {T₀ : Edge c u} {T₁ : Edge c v}
    {α₀ : Edge w u} {α₁ : Edge w u'} {qR : Edge u' v}
    (B : MiddlePrismClassBoundary P Q R T₀ T₁ α₀ α₁ qR) :
    MiddlePrismClassEquation T₀ T₁ α₀ α₁ qR :=
  middlePrism_classReadback P Q R B.shared₂ B.shared₁ B.constant₂ B.constant₁ B.constant₀
    T₀ T₁ α₀ α₁ qR B.lower B.upper B.diagonal₀ B.diagonal₁ B.sourceMove

end

end HigherToposTheory.HoyoisEquivalenceRecognition
