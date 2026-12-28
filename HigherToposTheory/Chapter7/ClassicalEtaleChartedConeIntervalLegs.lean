module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedConeInterval
import all HigherToposTheory.Chapter7.ClassicalEtaleEvaluationConeLift
import all HigherToposTheory.Chapter7.ClassicalEtaleSourceConeCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovRadialTransport
import all HigherToposTheory.Chapter7.ClassicalEtaleConeIntervalLegReadback

/-! Restrictions of the coherent interval comparison to the original radial legs. -/

open AlgebraicGeometry CategoryTheory Limits HomotopicalAlgebra MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality HoyoisFullDHI

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{u})

private abbrev chartedIntervalBaseAt (Y : KanCat.{u}) : BaseComparison X Y :=
  let I := fixedGlobalSectionsSiteData (topology X)
  chartedBoundedSourceBaseEdge (topology X) (terminalIsTerminal (C := Site X))
    I.I I.hIcof I.hIw I.dI Y

private abbrev ChartedConeIntervalEdge {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  Edge (functionSpaceVertexEquiv _ _ (liftedCoefficientInterval (topology X) (X := ⊤_ (Site X)) f))
    (functionSpaceVertexEquiv _ _ (sourceCoefficientInterval (topology X) (X := ⊤_ (Site X)) f))

private def chartedIntervalConeLeft {Y Z : KanCat.{u}} {f : Y ⟶ Z}
    (t : ChartedConeIntervalEdge X f) :
    Edge (functionSpaceVertexEquiv _ _ (evLift X Y)) (functionSpaceVertexEquiv _ _ (source X Y)) :=
  coneIntervalEndpoint
    (H := liftedIndConeHomotopy (originalEvaluationHomotopy (topology X) (⊤_ (Site X)) f))
    (K := boundedSourceConeCoefficientHomotopy (topology X) (⊤_ (Site X)) f) t 0

private def chartedIntervalConeRight {Y Z : KanCat.{u}} {f : Y ⟶ Z}
    (t : ChartedConeIntervalEdge X f) :
    Edge (functionSpaceVertexEquiv _ _ (evLift X Z)) (functionSpaceVertexEquiv _ _ (source X Z)) :=
  coneIntervalEndpoint
    (H := liftedIndConeHomotopy (originalEvaluationHomotopy (topology X) (⊤_ (Site X)) f))
    (K := boundedSourceConeCoefficientHomotopy (topology X) (⊤_ (Site X)) f) t 1

private def chartedIntervalApexLeft {Y Z : KanCat.{u}} {f : Y ⟶ Z}
    (t : ChartedConeIntervalEdge X f) : ApexComparison X Y :=
  coneComparisonApex (chartedIntervalConeLeft X (f := f) t)

private def chartedIntervalApexRight {Y Z : KanCat.{u}} {f : Y ⟶ Z}
    (t : ChartedConeIntervalEdge X f) : ApexComparison X Z :=
  coneComparisonApex (chartedIntervalConeRight X (f := f) t)

private theorem coneIntervalEndpoint_readsLegs {T V : SSet.{u + 1}}
    {q₀ q₁ r₀ r₁ : simplicialRightCone T ⟶ V}
    {H : SSet.Homotopy q₀ q₁} {K : SSet.Homotopy r₀ r₁}
    (t : Edge (functionSpaceVertexEquiv _ _ (coefficientInterval H))
      (functionSpaceVertexEquiv _ _ (coefficientInterval K)))
    (i : Fin 2)
    (e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram (![q₀, q₁] i)))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram (![r₀, r₁] i))))
    (h : ((t.map (arrowEndpoint _ i)).map ((MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app V)).edge =
      e.edge) :
    ∀ j : T _⦋0⦌,
      homMk (colimitConeLeg (![q₀, q₁] i) j) ≫ homMk (coneComparisonApex (coneIntervalEndpoint t i)) =
        homMk (functionSpaceEdgeValue e j) ≫ homMk (colimitConeLeg (![r₀, r₁] i) j) :=
  coneComparison_readsLegs (coneIntervalEndpoint t i) e h

private theorem coneIntervalLeft_readsLegs {T V : SSet.{u + 1}}
    {q₀ q₁ r₀ r₁ : simplicialRightCone T ⟶ V}
    {H : SSet.Homotopy q₀ q₁} {K : SSet.Homotopy r₀ r₁}
    (t : Edge (functionSpaceVertexEquiv _ _ (coefficientInterval H))
      (functionSpaceVertexEquiv _ _ (coefficientInterval K)))
    (e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram q₀))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram r₀)))
    (h : ((t.map (arrowEndpoint _ 0)).map ((MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app V)).edge =
      e.edge) :
    ∀ j : T _⦋0⦌,
      homMk (colimitConeLeg q₀ j) ≫ homMk (coneComparisonApex (coneIntervalEndpoint t 0)) =
        homMk (functionSpaceEdgeValue e j) ≫ homMk (colimitConeLeg r₀ j) :=
  coneIntervalEndpoint_readsLegs t 0 e h

private theorem coneIntervalRight_readsLegs {T V : SSet.{u + 1}}
    {q₀ q₁ r₀ r₁ : simplicialRightCone T ⟶ V}
    {H : SSet.Homotopy q₀ q₁} {K : SSet.Homotopy r₀ r₁}
    (t : Edge (functionSpaceVertexEquiv _ _ (coefficientInterval H))
      (functionSpaceVertexEquiv _ _ (coefficientInterval K)))
    (e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram q₁))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram r₁)))
    (h : ((t.map (arrowEndpoint _ 1)).map ((MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app V)).edge =
      e.edge) :
    ∀ j : T _⦋0⦌,
      homMk (colimitConeLeg q₁ j) ≫ homMk (coneComparisonApex (coneIntervalEndpoint t 1)) =
        homMk (functionSpaceEdgeValue e j) ≫ homMk (colimitConeLeg r₁ j) :=
  coneIntervalEndpoint_readsLegs t 1 e h

set_option maxHeartbeats 200000 in
/-- The same interval equivalence induces both space-valued radial squares. -/
private theorem exists_chartedConeInterval_readsLegs {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    ∃ t : ChartedConeIntervalEdge X f, IsIso (homMk t) ∧
      ReadsOriginalLegs X (chartedIntervalBaseAt X Y) (chartedIntervalApexLeft X (f := f) t) ∧
      ReadsOriginalLegs X (chartedIntervalBaseAt X Z) (chartedIntervalApexRight X (f := f) t) := by
  let I := fixedGlobalSectionsSiteData (topology X)
  obtain ⟨t, ht, h₀, h₁⟩ := exists_chartedBoundedConeInterval_aux (topology X) (terminalIsTerminal (C := Site X))
    I.I I.hIcof I.hIw I.dI f
  let H : SSet.Homotopy (evLift X Y) (evLift X Z) :=
    liftedIndConeHomotopy (originalEvaluationHomotopy (topology X) (⊤_ (Site X)) f)
  let K : SSet.Homotopy (source X Y) (source X Z) :=
    boundedSourceConeCoefficientHomotopy (topology X) (⊤_ (Site X)) f
  refine ⟨t, ht, ?_, ?_⟩
  · unfold ReadsOriginalLegs chartedIntervalApexLeft chartedIntervalConeLeft
    intro j
    change (D X) _⦋0⦌ at j
    with_reducible exact
      coneIntervalLeft_readsLegs (H := H) (K := K) t (chartedIntervalBaseAt X Y) h₀ j
  · unfold ReadsOriginalLegs chartedIntervalApexRight chartedIntervalConeRight
    intro j
    change (D X) _⦋0⦌ at j
    with_reducible exact
      coneIntervalRight_readsLegs (H := H) (K := K) t (chartedIntervalBaseAt X Z) h₁ j


/-- On components both apices of the interval comparison recover the existing
charted apex maps. -/
private theorem chartedIntervalApex_components {Y Z : KanCat.{u}} {f : Y ⟶ Z}
    (t : ChartedConeIntervalEdge X f)
    (h₀ : ReadsOriginalLegs X (chartedIntervalBaseAt X Y) (chartedIntervalApexLeft X (f := f) t))
    (h₁ : ReadsOriginalLegs X (chartedIntervalBaseAt X Z) (chartedIntervalApexRight X (f := f) t)) :
    πEdge (chartedIntervalApexLeft X (f := f) t) = πEdge (chartedApex X Y) ∧
    πEdge (chartedIntervalApexRight X (f := f) t) = πEdge (chartedApex X Z) := by
  let I := fixedGlobalSectionsSiteData (topology X)
  exact ⟨originalApexComparison_component_unique X (chartedIntervalBaseAt X Y) _ _ h₀
    (chartedBoundedSourceApexEdge_leg (topology X) (terminalIsTerminal (C := Site X))
      I.I I.hIcof I.hIw I.dI Y),
    originalApexComparison_component_unique X (chartedIntervalBaseAt X Z) _ _ h₁
    (chartedBoundedSourceApexEdge_leg (topology X) (terminalIsTerminal (C := Site X))
      I.I I.hIcof I.hIw I.dI Z)⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
