module

public import HigherToposTheory.Chapter7.DisjointEtaleChartPairingSource
import all HigherToposTheory.Chapter7.DisjointEtaleChartCoherentTarget
import all HigherToposTheory.Chapter7.DisjointEtaleChartMappingClass
import all HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaPoints
import all HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaMate

/-! The precise source-side input for the restricted chart pairing. -/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false

/-- The literal small Yoneda chart source after lifting its test index
and then its values. -/
abbrev chartPairedLiteralSource (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (b ≫ chartSmallYonedaModel (chartSmallYonedaSource I)) ≫
    spacesValueUniverseLift.{u}

/-- The direct singular source of the original chart unit. -/
abbrev chartPairedSingularSource (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :=
  mappingSpaceDiagram (chartPointDiagram K ≫ opFunctor.map (chartSectionsLeft I)) b

/-- A coherent source comparison is a class in the homotopy category
of diagrams over the original chart test index. -/
abbrev ChartPairedSourceComparison (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :=
  chartSectionDiagramObject (chartPairedLiteralSource I b) ≅
    chartSectionDiagramObject (chartPairedSingularSource I b)

/-- Evaluate a source comparison with the actual literal and singular
endpoint transports at the original test vertex. -/
def chartPairedSourceEvaluation (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (s : ChartPairedSourceComparison I b) (k : K _⦋0⦌) :
    let x := chartSmallYonedaSource I
    let y := b.app (op ⦋0⦌) k
    chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk ((chartSmallYonedaModel x).app (op ⦋0⦌) y)) ≅
      HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan x y)) :=
  let E := mapHomotopyCategory (evalAtVertex (K := (SSet.uliftFunctor.{u + 2, u + 1}).obj K)
    (ULift.up k) spaces.{u + 1})
  eqToIso (chartEval_vertex (chartPairedLiteralSource I b) k).symm ≪≫ E.mapIso s ≪≫
    eqToIso (chartSectionMappingComparison_point_aux I b k).choose

/-- The source class must realize the existing c52 point transport on
the literal small Yoneda value at each original test vertex. -/
def ChartPairedSourceEvaluationSpec (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (s : ChartPairedSourceComparison I b) : Prop :=
  ∀ (k : K _⦋0⦌),
    let x := chartSmallYonedaSource I
    let y := b.app (op ⦋0⦌) k
    ∀ c : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
        HomotopyCategory.mk ((chartSmallYonedaModel x).app (op ⦋0⦌) y),
      chartLiftedPointEquiv _ c ≫ (chartPairedSourceEvaluation I b s k).hom =
        chartSingularKanPoint x y (chartSmallYonedaToSingularPoints x y c)

/-- The bridge required from the source provider, including its specified
evaluation. -/
abbrev ChartPairedSourceInput (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) : Prop :=
  ∃ s : ChartPairedSourceComparison I b, ChartPairedSourceEvaluationSpec I b s

/-- Given the source bridge, the comparison is the source class followed
by the actual Book paired component and the literal target comparison. -/
def chartPairedCompleteComparison (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (s : ChartPairedSourceComparison I b) :
    chartSectionDiagramObject (chartPairedLiteralSource I b) ≅
      chartSectionDiagramObject (chartLiftedSectionDiagram I b) :=
  s ≪≫ chartCoherentLiftedUnit I b

theorem chartPairedCompleteComparison_hom (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (s : ChartPairedSourceComparison I b) :
    (chartPairedCompleteComparison I b s).hom =
      s.hom ≫ chartPairedDirectClass I b ≫ (chartCoherentTargetComparison I b).hom := by
  rw [chartPairedDirectClass_lifted]
  rfl

set_option maxHeartbeats 650000 in
/-- Evaluation of the direct Book pairing followed by the literal target
comparison, using exactly the endpoint transports of the chart unit. -/
def chartPairedLiftedEvaluation (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (k : K _⦋0⦌) :
    let x := chartSmallYonedaSource I
    let y := b.app (op ⦋0⦌) k
    HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan x y)) ⟶
      chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk ((chartSectionsFunctor I).app (op ⦋0⦌) y)) :=
  let E := mapHomotopyCategory (evalAtVertex (K := (SSet.uliftFunctor.{u + 2, u + 1}).obj K)
    (ULift.up k) spaces.{u + 1})
  eqToHom (chartSectionMappingComparison_point_aux I b k).choose.symm ≫
    E.map (chartPairedDirectClass I b ≫ (chartCoherentTargetComparison I b).hom) ≫
    eqToHom (chartEval_vertex (chartLiftedSectionDiagram I b) k)

theorem chartPairedLiftedEvaluation_eq (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (k : K _⦋0⦌) :
    chartPairedLiftedEvaluation I b k = chartCoherentLiftedUnitEvaluation I b k := by
  unfold chartPairedLiftedEvaluation
  rw [chartPairedDirectClass_lifted]
  rfl

/-- The original finite discrete point read through the Book pairing,
using the actual labeled point of the chart colimit. -/
def chartPairedLiftedPoint (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
      chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk ((b ≫ chartSectionsFunctor I).app (op ⦋0⦌) k)) :=
  chartSingularKanPoint _ _ ((singularMappingPointEquiv _ _).symm
    ((chartSectionsUnitReadback I).hom ≫ (chartLabeledDiscreteIso I).hom ≫ f)) ≫
    chartPairedLiftedEvaluation I b k

theorem chartPairedLiftedPoint_eq (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    chartPairedLiftedPoint I b k f = chartCoherentLiftedUnitPoint I b k f := by
  unfold chartPairedLiftedPoint
  rw [chartPairedLiftedEvaluation_eq]
  rfl

/-- If the actual source class has the prescribed evaluation, the
composite reads the original small Yoneda point as the actual paired
point at the same chart test. -/
theorem chartPairedCompletePoint_eq (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (s : ChartPairedSourceComparison I b) (hs : ChartPairedSourceEvaluationSpec I b s) (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    let y := b.app (op ⦋0⦌) k
    chartLiftedPointEquiv _ (chartSmallYonedaDiscretePoint I y f) ≫
      (chartPairedSourceEvaluation I b s k).hom ≫ chartPairedLiftedEvaluation I b k =
      chartPairedLiftedPoint I b k f := by
  dsimp only
  rw [← Category.assoc, hs k]
  unfold chartPairedLiftedPoint chartSmallYonedaDiscretePoint
  simp only [chartSmallYonedaClassEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]

/-- On an original edge the source specification requires precisely the
c51 singular edge class. -/
theorem chartPairedSourceEvaluation_edge (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u})
    (s : ChartPairedSourceComparison I b) (hs : ChartPairedSourceEvaluationSpec I b s) (k : K _⦋0⦌)
    (e : Edge (chartSmallYonedaSource I) (b.app (op ⦋0⦌) k)) :
    chartLiftedPointEquiv _ (chartSmallYonedaEdgeClass e) ≫
      (chartPairedSourceEvaluation I b s k).hom = chartSingularKanPoint _ _ (singularMappingEdgeClass e) :=
  (hs k (chartSmallYonedaEdgeClass e)).trans
    (congrArg (chartSingularKanPoint _ _) (chartSmallYonedaToSingularPoints_edge e))

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
