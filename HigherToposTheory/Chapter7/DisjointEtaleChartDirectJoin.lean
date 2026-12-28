module
public import HigherToposTheory.Chapter7.DisjointEtaleChartOppositeJoin
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeJoin
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeUnitPrism
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.RepresentableCollage
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeClasses
import all HigherToposTheory.Chapter7.DisjointEtaleChartCounitClasses
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositePrism
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositeCounitEdge
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeClassifierEdge
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSourcePrism
public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
public noncomputable section
open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.PresentableRepresentability
open scoped Simplicial
namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
universe u
set_option backward.isDefEq.respectTransparency false

local notation "W" => chartOppositeStrictTransport
local notation "Q" => toSimplicialGeometricHomotopyCategory


open HigherToposTheory.NativeCoherentOpposite (opHom)

private abbrev directUnit := cgEnrichmentAdjunction.unit.app B.{u}
private abbrev anchorOp (I : Type u) :=
  (coherentNerveVertexEquiv (O B.{u})).symm (op (strictAnchor I))

def chartDirectUnitPrism (I : Type u) : ChartSourcePrism.{u} :=
  (U.map (lift (SSet.const (anchorOp I)) E.{u}.inv ≫ nerveProductPair (O B.{u}) B.{u}) ▷ _) ≫
    twoVariableHomPrism bKan chartStrictRaisedKan directUnit.{u}

theorem chartStrictPrism_join (I : Type u) :
    SSet.ι₀ ≫ chartPulledUnitPrism I = SSet.ι₀ ≫ chartDirectUnitPrism I := by
  rw [chartPulledUnitPrism_source, chartDirectUnitPrism, prism_left, twoVariableHomPrism_ι₀,
    ← strictDirectSource_label, map_nerveHomDiagram, SSet.comp_const]
  erw [Category.comp_id]
  rfl

private theorem directIndex :
    realizationSingularNerveUnit spaces.{u} ≫ N.map strictChartSingularFunctor.{u} =
      E.{u}.inv ≫ N.map directUnit.{u} := by
  let R := coherentRealization.{u + 1}
  let c := coherentRealizationAdjunction.counit.app B.{u}
  let F := strictChartCounitFunctor.{u}
  have hn : rsUnit spaces.{u} ≫ strictChartSingularFunctor.{u} = F ≫ directUnit.{u} :=
    (cgEnrichmentAdjunction.unit.naturality F).symm
  change topUnit spaces.{u} ≫ N.map strictChartSingularFunctor.{u} = _
  rw [topologicalUnit_eq, Category.assoc, ← N.map_comp, hn, N.map_comp, ← Category.assoc]
  have ht : coherentRealizationAdjunction.unit.app spaces.{u} ≫ N.map (R.map E.{u}.inv) =
      E.{u}.inv ≫ coherentRealizationAdjunction.unit.app Z.{u} :=
    (coherentRealizationAdjunction.unit.naturality E.{u}.inv).symm
  change (coherentRealizationAdjunction.unit.app spaces.{u} ≫ N.map (R.map E.{u}.inv ≫ c)) ≫ _ = _
  rw [Functor.map_comp, ← Category.assoc, ht, Category.assoc E.{u}.inv _ (N.map c),
    coherentRealizationAdjunction.right_triangle_components B.{u}]
  erw [Category.comp_id]

theorem chartDirectPrism_join (I : Type u) :
    SSet.ι₁ ≫ chartDirectCounitPrism I = SSet.ι₁ ≫ chartDirectUnitPrism I := by
  rw [chartDirectCounitPrism, chartDirectUnitPrism, prism_right, prism_right,
    twoVariableHomPrism_ι₁, twoVariableHomPrism_ι₁]
  let p : spaces.{u} ⟶ spaces.{u}.op := SSet.const (SSet.opObjEquiv.symm (chartSmallYonedaSource I))
  let j : realizationSingularCategory spaces.{u} ⟶ _ := strictChartSingularFunctor.{u}
  let t := realizationSingularNerveUnit spaces.{u}
  have hp : (p ≫ oppositeNerveUnit spaces.{u}) ≫ N.map (opHom j) =
      (SSet.const (anchorOp I) : spaces.{u} ⟶ _) ≫ N.map (opHom directUnit.{u}) := by
    change (p ≫ opFunctor.map t ≫ (reversedNerveIso _).hom) ≫ _ = _
    erw [Category.assoc, Category.assoc, ← reversedNerveIso_natural_direct j,
      ← opFunctor.map_comp_assoc, directIndex, Functor.map_comp, Category.assoc,
      reversedNerveIso_natural_direct directUnit.{u}]
    dsimp only [p]
    rw [SSet.const_comp, SSet.const_comp]
    have hv : (reversedNerveIso B.{u}).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (chartStrictVertexOf (chartSmallYonedaSource I))) = anchorOp I := by
      apply (Equiv.eq_symm_apply _).2
      exact (coherentNerveVertexEquiv_eval _).trans (congrArg op (coherentNerveVertexEquiv_eval _).symm)
    exact congrArg (fun v ↦ (SSet.const v : spaces.{u} ⟶ _) ≫ N.map (opHom directUnit.{u})) hv
  have h := nerveHomDiagram_comp chartStrictRaisedKan (p ≫ oppositeNerveUnit spaces.{u}) t j j
    (pulledTwoVariableHom chartStrictRaisedKan j) rfl
  erw [hp, directIndex] at h
  exact h.symm.trans (nerveHomDiagram_comp chartStrictRaisedKan (SSet.const (anchorOp I)) E.{u}.inv
    directUnit.{u} directUnit.{u} (pulledTwoVariableHom chartStrictRaisedKan directUnit.{u}) rfl)

private abbrev directUnitComponent (I : Type u) (y : spaces.{u} _⦋0⦌) :=
  twoVariableHomComponent bKan chartStrictRaisedKan directUnit.{u}
    (op (strictAnchor I), chartStrictObject y)

private theorem directUnit_vertical (I : Type u) (y : spaces.{u} _⦋0⦌) :
    lift (SSet.const (ULift.up y)) (𝟙 _) ≫ chartDirectUnitPrism I =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (directUnitComponent I y)).edge := by
  let v := (op (strictAnchor I), chartStrictObject y)
  let p := lift (SSet.const (anchorOp I)) E.{u}.inv ≫ nerveProductPair (O B.{u}) B.{u}
  have hv : p.app (op ⦋0⦌) y = (coherentNerveVertexEquiv _).symm v := by
    apply (Equiv.eq_symm_apply _).mpr
    rw [coherentNerveVertexEquiv_eval]
    let a : spaces.{u} ⟶ N.obj (O B.{u}) := SSet.const (anchorOp I)
    change ((a.app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩, (chartStrictVertexOf y).obj ⟨⟨0⟩⟩) = _
    have ha : a.app (op ⦋0⦌) y = anchorOp I := const_app_zero_vertex _ _
    exact Prod.ext ((congrArg (fun z ↦ z.obj ⟨⟨0⟩⟩) ha).trans
      ((coherentNerveVertexEquiv_eval _).symm.trans (Equiv.apply_symm_apply _ _)))
      (coherentNerveVertexEquiv_eval _).symm
  unfold chartDirectUnitPrism
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  refine (congrArg (fun z ↦ lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u+2})) ≫
    twoVariableHomPrism bKan chartStrictRaisedKan directUnit.{u})
    (congrArg ULift.up hv)).trans ?_
  exact twoVariableHomPrism_vertical _ _ _ v

theorem chartDirectUnitPrism_isIso (I : Type u) :
    IsIso (chartPrismClass (chartDirectUnitPrism I)) := by
  apply chartPrismClass_isIso
  intro y
  refine ⟨_, _, _, directUnit_vertical I y, ?_⟩
  exact cgGeometricRealization_unit_weakEquivalence
    (strictAnchor I ⟶[SSet.{u + 1}] chartStrictObject y)

/-- The chosen printed-to-direct comparison on the original classifier.
All five arrows come from the specified chart prisms. -/
def chartPrintedToDirectIso (I : Type u) :
    chartSectionDiagramObject (printedCovariantYonedaRestriction (chartSmallYonedaSource I)) ≅
      chartSectionDiagramObject (mappingSpaceDiagram
        (SSet.const (SSet.opObjEquiv.symm (chartSmallYonedaSource I))) (𝟙 spaces.{u})) :=
  let _ := chartDirectUnitPrism_isIso I
  let _ := chartDirectCounitPrism_isIso I
  chartPrintedToStrictIso I ≪≫
    eqToIso (congrArg chartSectionDiagramObject (chartStrictPrism_join I)) ≪≫
    asIso (chartPrismClass (chartDirectUnitPrism I)) ≪≫
    eqToIso (congrArg chartSectionDiagramObject (chartDirectPrism_join I).symm) ≪≫
    (asIso (chartPrismClass (chartDirectCounitPrism I))).symm ≪≫
    eqToIso (congrArg chartSectionDiagramObject (chartDirectCounitPrism_source I))

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
