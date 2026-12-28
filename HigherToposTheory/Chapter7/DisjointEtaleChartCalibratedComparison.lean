module

public import HigherToposTheory.Chapter7.DisjointEtaleChartCalibratedSource
import all HigherToposTheory.Chapter7.DisjointEtaleChartPairingSourceBoundary
import all HigherToposTheory.Chapter7.DisjointEtaleChartCoherentTarget

/-! Evaluation of the complete, specified comparison on the original chart. -/

public noncomputable section
open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u
set_option backward.isDefEq.respectTransparency false

/-- The literal small Yoneda diagram compared to the lifted section diagram
using the five prisms, the Book pairing and the fixed target. -/
def chartCalibratedComparison (I : Type u) {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) :
    chartSectionDiagramObject (chartPairedLiteralSource I b) ≅
      chartSectionDiagramObject (chartLiftedSectionDiagram I b) :=
  chartPairedCompleteComparison I b (chartCalibratedSource I b)

/-- Apply the evaluated composite to the original literal point. -/
def chartCalibratedPoint (I : Type u) {K : SSet.{u+1}} (b : K ⟶ spaces.{u})
    (k : K _⦋0⦌) (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u+1}) ⟶
      chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk ((b ≫ chartSectionsFunctor I).app (op ⦋0⦌) k)) :=
  let E := mapHomotopyCategory (evalAtVertex (K := (SSet.uliftFunctor.{u+2,u+1}).obj K)
    (ULift.up k) spaces.{u+1})
  chartLiftedPointEquiv _ (chartSmallYonedaDiscretePoint I (b.app (op ⦋0⦌) k) f) ≫
    eqToHom (chartEval_vertex (chartPairedLiteralSource I b) k).symm ≫
    E.map (chartCalibratedComparison I b).hom ≫
    eqToHom (chartEval_vertex (chartLiftedSectionDiagram I b) k)

/-- The specified composite reads each original point through the existing
labeled Book pairing. -/
theorem chartCalibratedPoint_eq (I : Type u) {K : SSet.{u+1}} (b : K ⟶ spaces.{u})
    (k : K _⦋0⦌) (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    chartCalibratedPoint I b k f = chartPairedLiftedPoint I b k f := by
  refine Eq.trans ?_ (chartPairedCompletePoint_eq I b _ (chartCalibratedSource_spec I b) k f)
  simp only [chartCalibratedPoint, chartCalibratedComparison, chartPairedCompleteComparison_hom,
    chartPairedSourceEvaluation, chartPairedLiftedEvaluation, Iso.trans_hom, eqToIso.hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
