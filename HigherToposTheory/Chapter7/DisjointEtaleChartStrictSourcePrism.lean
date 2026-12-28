module

public import HigherToposTheory.Chapter7.DisjointEtaleChartOppositeUnitPrism
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-! The direct strict counit prism on the original chart source. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u
set_option backward.isDefEq.respectTransparency false

private abbrev chartStrictRS := realizationSingularCategory spaces.{u}
/-- The Hom values of the strict singular Kan presentation are Kan complexes. -/
abbrev chartStrictRaisedKan (x y : ↑((cgRealizationEnrichmentFunctor.{u + 1} ⋙
    cgSingularEnrichmentFunctor.{u + 1}).obj chartStrictKanEnrichment.{u})) :
    (x ⟶[SSet.{u + 1}] y).KanComplex :=
  singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj chartStrictKanEnrichment.{u}) x y

private def chartDirectCounitPrismBase (I : Type u) :
    spaces.{u} ⟶ N.obj (SimplicialCategoryProduct.obj (O chartStrictRS.{u}) chartStrictRS.{u}) :=
  lift (SSet.const (SSet.opObjEquiv.symm (chartSmallYonedaSource I)) ≫ oppositeNerveUnit spaces.{u})
    (realizationSingularNerveUnit spaces.{u}) ≫ nerveProductPair _ _

/-- The actual two-variable Hom prism restricted to the original chart
source and test classifier, using the classifier action and strict counit. -/
def chartDirectCounitPrism (I : Type u) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  (U.map (chartDirectCounitPrismBase I) ▷ _) ≫
    twoVariableHomPrism (realizationSingularCategory_kanComplex spaces.{u})
      chartStrictRaisedKan strictChartSingularFunctor.{u}

private theorem chartDirectCounitPrismBase_vertex (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (chartDirectCounitPrismBase I).app (op ⦋0⦌) y =
      (coherentNerveVertexEquiv _).symm (op (printedYonedaObject (chartSmallYonedaSource I)),
        printedYonedaObject y) := by
  apply (Equiv.eq_symm_apply _).mpr
  rw [coherentNerveVertexEquiv_eval]
  let x := chartSmallYonedaSource I
  let p : spaces.{u} ⟶ N.obj (O chartStrictRS.{u}) :=
    SSet.const (SSet.opObjEquiv.symm x) ≫ oppositeNerveUnit spaces.{u}
  let q : spaces.{u} ⟶ N.obj chartStrictRS.{u} := realizationSingularNerveUnit spaces.{u}
  change ((p.app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩, (q.app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩) = _
  have hp : p.app (op ⦋0⦌) y =
      (coherentNerveVertexEquiv (O chartStrictRS.{u})).symm (op (printedYonedaObject x)) := by
    change (oppositeNerveUnit spaces.{u}).app (op ⦋0⦌)
      ((SSet.const (SSet.opObjEquiv.symm x) : spaces.{u} ⟶ _).app (op ⦋0⦌) y) = _
    rw [const_app_zero_vertex, oppositeNerveUnit_vertex]
  exact Prod.ext ((congrArg (fun v ↦ v.obj ⟨⟨0⟩⟩) hp).trans
    ((coherentNerveVertexEquiv_eval _).symm.trans (Equiv.apply_symm_apply _ _)))
    ((coherentNerveVertexEquiv_eval (C := chartStrictRS.{u}) (q.app (op ⦋0⦌) y)).symm.trans
      (printedYonedaObject_unit y))

/-- The same normalized Hom map as an arrow of Kan complexes. -/
def chartDirectCounitKanMap (I : Type u) (y : spaces.{u} _⦋0⦌) :
    chartSingularMappingKan (chartSmallYonedaSource I) y ⟶
      (⟨chartStrictSingularObject (chartSmallYonedaSource I) ⟶[SSet.{u + 1}]
        chartStrictSingularObject y, chartStrictRaisedKan _ _⟩ : KanCat.{u + 1}) :=
  ObjectProperty.homMk (chartStrictSingularCounitMap I y)

set_option maxHeartbeats 280000 in
/-- The vertical of the displayed chart prism is the Kan map whose
geometric action on the original edge was checked by strict counit cancellation. -/
theorem chartDirectCounitPrism_vertical (I : Type u) (y : spaces.{u} _⦋0⦌) :
    lift (SSet.const (ULift.up y) : (Δ[1] : SSet.{u + 2}) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      chartDirectCounitPrism I =
      kanOrdinaryIntervalEdge (chartDirectCounitKanMap I y) := by
  let x := chartSmallYonedaSource I
  let J := strictChartSingularFunctor.{u}
  let P := chartDirectCounitPrismBase I
  let v := (op (printedYonedaObject x), printedYonedaObject y)
  have hv : (U.map P).app (op ⦋0⦌) (ULift.up y) =
      ULift.up ((coherentNerveVertexEquiv _).symm v) :=
    congrArg ULift.up (chartDirectCounitPrismBase_vertex I y)
  unfold chartDirectCounitPrism
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp, hv]
  refine (twoVariableHomPrism_vertical (realizationSingularCategory_kanComplex spaces.{u})
    chartStrictRaisedKan J v).trans ?_
  exact congrArg (fun e : spaces.{u + 1} _⦋1⦌ ↦ SSet.yonedaEquiv.symm e)
    (spacesEdgeOfHom_homMap J (realizationSingularCategory_kanComplex spaces.{u})
      chartStrictRaisedKan (strictChartSingularFunctor_obj x) (strictChartSingularFunctor_obj y))

/-- The direct prism vertical and the transported opposite classifier and
counit verticals agree on the original chart edge. -/
theorem chartDirectOppositePrismVerticals_edge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    let Q := toSimplicialGeometricHomotopyCategory
    singularMappingEdgeClass (opEdge e) ≫ Q.map (chartOppositeClassifierHomMap I y) ≫
      Q.map (chartOppositeCounitNormalizedMap I y) ≫
        Q.map (chartOppositeCounitSingularHomTransport I y) =
      singularMappingEdgeClass e ≫ Q.map (chartDirectCounitKanMap I y).hom :=
  chartOppositeClassifierCounit_edge I e

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
