module
public import HigherToposTheory.Chapter7.DisjointEtaleChartPrintedEvaluation
import all HigherToposTheory.Chapter7.DisjointEtaleChartPrintedEvaluation
import all HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaPoints
import all HigherToposTheory.Chapter7.DisjointEtaleChartMappingClass
import all HigherToposTheory.Chapter7.DisjointEtaleChartCoherentTarget
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter7.DisjointEtaleChartPairingSourceBoundary
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter1.SimplicialLocalizedVertices

/-! The selected coherent source comparison on the original chart tests. -/

public noncomputable section
open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
universe u
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 450000 in
/-- Read the specific printed comparison on the original edge using the
fixed front leg of the literal small Yoneda model. -/
private theorem chartPrintedToDirectIso_edge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y)
    (ht : (mapHomotopyCategory (evalAtVertex
        (K := (SSet.uliftFunctor.{u+2,u+1}).obj spaces.{u}) (ULift.up y) spaces.{u+1})).obj
      (chartSectionDiagramObject (mappingSpaceDiagram
        (SSet.const (SSet.opObjEquiv.symm (chartSmallYonedaSource I))) (𝟙 spaces.{u}))) =
      HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan (chartSmallYonedaSource I) y))) :
    let x := chartSmallYonedaSource I
    let E := mapHomotopyCategory (evalAtVertex
      (K := (SSet.uliftFunctor.{u+2,u+1}).obj spaces.{u}) (ULift.up y) spaces.{u+1})
    chartLiftedPointEquiv _ (chartSmallYonedaEdgeClass e) ≫
      eqToHom (chartEval_vertex (chartSmallYonedaLift x) y).symm ≫
      E.map (chartSmallYonedaLift_corepresented x).some.hom ≫
      E.map (chartPrintedToDirectIso I).hom ≫ eqToHom ht =
        chartSingularKanPoint _ _ (singularMappingEdgeClass e) := by
  intro x E
  have hs := (chartEval_vertex (printedCovariantYonedaRestriction x) y).trans
    (congrArg HomotopyCategory.mk (printedCovariantYonedaVertex_eq x y))
  have h : chartLiftedPointEquiv _ (chartSmallYonedaEdgeClass e) ≫
      (chartSmallYonedaAtIso x y).hom =
      readPoint (chartOriginalOppositeKan I y) (singularMappingEdgeClass (opEdge e)) := by
    have hc := (chartSmallYonedaOppositePointEquiv x y).apply_symm_apply
      (singularMappingEdgeClass (opEdge e))
    apply (readPoint (chartOriginalOppositeKan I y)).symm.injective
    rw [Equiv.symm_apply_apply]
    simp only [chartSmallYonedaOppositePointEquiv, Equiv.trans_apply, Iso.homCongr_apply,
      Iso.refl_inv, Category.id_comp] at hc
    exact hc
  have hh := printed_edge I e hs.symm ht
  rw [← h] at hh
  simp only [chartSmallYonedaAtIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hh
  exact hh

private abbrev restrictSource {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) :=
  (MonoidalClosed.pre ((SSet.uliftFunctor.{u+2,u+1}).map b)).app spaces.{u+1}

private theorem restrictSource_obj {K : SSet.{u+1}} (b : K ⟶ spaces.{u})
    (f : largeTestIndex.{u} ⟶ spaces.{u+1}) :
    (mapHomotopyCategory (restrictSource b)).obj (chartSectionDiagramObject f) =
      chartSectionDiagramObject ((SSet.uliftFunctor.{u+2,u+1}).map b ≫ f) := by
  simp only [chartSectionDiagramObject, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _)

private theorem restrict_literal (I : Type u) {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) :
    (mapHomotopyCategory (restrictSource b)).obj
      (chartSectionDiagramObject (chartSmallYonedaLift (chartSmallYonedaSource I))) =
      chartSectionDiagramObject (chartPairedLiteralSource I b) := by
  rw [restrictSource_obj, chartSmallYonedaLift, chartPairedLiteralSource, Functor.map_comp, Category.assoc]

private theorem restrict_direct (I : Type u) {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) :
    (mapHomotopyCategory (restrictSource b)).obj (chartSectionDiagramObject
      (mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm (chartSmallYonedaSource I))) (𝟙 spaces.{u}))) =
      chartSectionDiagramObject (chartPairedSingularSource I b) := by
  rw [restrictSource_obj, map_mappingSpaceDiagram, SSet.comp_const, Category.comp_id,
    chartPairedSingularSource, chartPointDiagram, SSet.const_comp]
  rfl

def chartCalibratedSource (I : Type u) {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) :
    ChartPairedSourceComparison I b :=
  eqToIso (restrict_literal I b).symm ≪≫
    (mapHomotopyCategory (restrictSource b)).mapIso
      ((chartSmallYonedaLift_corepresented (chartSmallYonedaSource I)).some ≪≫
        chartPrintedToDirectIso I) ≪≫ eqToIso (restrict_direct I b)

private theorem sourcePre_eval {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) (k : K _⦋0⦌) :
    mapHomotopyCategory (restrictSource b) ⋙
        mapHomotopyCategory (evalAtVertex (ULift.up k) spaces.{u+1}) =
      mapHomotopyCategory (evalAtVertex (K := largeTestIndex.{u})
        (ULift.up (b.app (op ⦋0⦌) k)) spaces.{u+1}) := by
  let g := evalAtVertex (K := (SSet.uliftFunctor.{u+2,u+1}).obj K) (ULift.up k) spaces.{u+1}
  exact (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (restrictSource b) g)).symm.trans
    (congrArg mapHomotopyCategory (evalAtVertex_pre _ _))

set_option maxHeartbeats 550000 in
theorem chartCalibratedSource_spec (I : Type u) {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) :
    ChartPairedSourceEvaluationSpec I b (chartCalibratedSource I b) := by
  apply (chartPairedSourceEvaluationSpec_iff_edge I b _).2
  intro k e
  let y := b.app (op ⦋0⦌) k
  let x := chartSmallYonedaSource I
  let D := mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm x)) (𝟙 spaces.{u})
  let T := mapHomotopyCategory (evalAtVertex (K := (SSet.uliftFunctor.{u+2,u+1}).obj K)
    (ULift.up k) spaces.{u+1})
  have ht := (Functor.congr_obj (sourcePre_eval b k) (chartSectionDiagramObject D)).symm.trans
    ((congrArg T.obj (restrict_direct I b)).trans (chartSectionMappingComparison_point_aux I b k).choose)
  have h := chartPrintedToDirectIso_edge I e ht
  have hc := Functor.congr_hom (sourcePre_eval b k)
    ((chartSmallYonedaLift_corepresented x).some ≪≫ chartPrintedToDirectIso I).hom
  dsimp only [Functor.comp_map] at hc
  simp only [chartPairedSourceEvaluation, chartCalibratedSource, Iso.trans_hom, eqToIso.hom,
    Functor.mapIso_hom, Functor.map_comp, eqToHom_map]
  simp only [Iso.trans_hom, Functor.map_comp] at hc
  rw [hc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact h

theorem chartCalibratedInput (I : Type u) {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) :
    ChartPairedSourceInput I b :=
  ⟨chartCalibratedSource I b, chartCalibratedSource_spec I b⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
