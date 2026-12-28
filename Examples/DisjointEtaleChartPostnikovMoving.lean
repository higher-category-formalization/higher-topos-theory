module

public import HigherToposTheory.Chapter7.DisjointEtaleChartPostnikovNormalization
public import HigherToposTheory.Chapter7.DisjointEtaleSplitApexReadback
public import Examples.ChartGeneratedEtaleComponentCollapse
public import Examples.DisjointEtaleDiscretePostnikovMoving
import all Examples.DisjointEtaleDiscretePostnikovMoving
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all HigherToposTheory.Chapter7.BoundedHypercoverVaryingCospan
import all HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison

/-! The actual moving chart collapse on both ends of the two-summand scheme
swap, with the selected bounded Postnikov comparison at each endpoint. -/

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.HoyoisFullDHI HigherToposTheory.HoyoisLocalizedComparison
open HigherToposTheory.HoyoisTestSpaceNaturality HigherToposTheory.HypercoverDisplayedColimit
open HigherToposTheory.DerivedHypercoverColimit HigherToposTheory.SliceClassification
open HigherToposTheory.ToposShape
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

private theorem swapTest_vertex (L : Type u) [Field L] (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    (twoSummandSwapTest L).app (op ⦋0⦌) t = spaces.ofKan (discreteKan Two.{u}) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have h (i : Fin 2) :
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          twoSummandSwapTest L = SSet.yonedaEquiv.symm (spaces.ofKan (discreteKan Two.{u})) := by
    fin_cases i
    · exact (stdSimplex.δ_one_eq_const.symm ▸ (spacesEdgeOfHom (swapDiscrete L)).δ_one_yonedaEquiv_symm)
    · exact (stdSimplex.δ_zero_eq_const.symm ▸ (spacesEdgeOfHom (swapDiscrete L)).δ_zero_yonedaEquiv_symm)
  have hi := congrArg SSet.yonedaEquiv (h i)
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hi

/-- The moving split chart square with the specified comparison at the
two-summand Postnikov test. -/
abbrev ChartPostnikovMovingSquare (L : Type u) [Field L] [IsSepClosed L]
    (a : ChartGeneratedStrict (twoFields L))
    (comparison : ∀ j : (Δ[1] : SSet.{u + 1}) ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet,
      ChartBoundedPostnikovComparison (twoFields L) j) : Prop :=
    let K := twoFields L
    let Y := discreteKan Two.{u}
    let J := smallAffineTopology K
    let X := smallAffineTerminal K
    let hX := smallAffineTerminalIsTerminal K
    let A := fixedGlobalSectionsSiteData J
    let z₀ := value A.M A.dM (X := X) Y
    let F := namedShape J hX A.a A.L A.ha A.hL A.haLex A.hLLex
    let H₀ := boundedActualCoefficientCylinder J hX A.a A.L A.ha A.hL A.haLex A.hLLex
    let N := boundedNaturalComparison J hX A.a A.L A.ha A.hL A.haLex A.hLLex H₀
    ∃ (q : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u})
      (hq : colimitConeDiagram q = strictDiagram Y)
      (d : Edge (colimitConeApex q) z₀)
      (s : HomotopyCategory.mk (colimitConeApex q) ≅
        HomotopyCategory.mk ((boundedMappingFunctor J X).app (op ⦋0⦌) (spaces.ofKan Y)))
      (f : HomotopyCategory.mk (F.app (op ⦋0⦌) (spaces.ofKan Y)) ≅ HomotopyCategory.mk z₀),
      IsColimitDiagram q ∧ s.hom ≫ homMk (homEdge N (spaces.ofKan Y)) ≫ f.hom = homMk d ∧
        ∃ (b : ChartGeneratedStrict K) (r : b ⟶ a)
          (z w : ((chartAffineStages K).obj b).obj (op ⦋0⦌)),
          z ≠ w ∧ ((chartAffineStages K).map r).app (op ⦋0⦌) z =
            ((chartAffineStages K).map r).app (op ⦋0⦌) w ∧
          ∃ j : (Δ[1] : SSet.{u + 1}) ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet,
            j ≫ (finitelyTruncatedObjects spaces.{u}).ι = twoSummandSwapTest L ∧
            j ≫ (finitelyTruncatedObjects spaces.{u}).ι ≠
              SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 Y)).edge ∧
            ∀ t : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
              ∃ ht : (j ≫ (finitelyTruncatedObjects spaces.{u}).ι).app (op ⦋0⦌) t =
                  spaces.ofKan Y,
              let C := nerve (AsSmall.{u + 1} (ChartGeneratedStrict K)ᵒᵖ)
              let e : C _⦋1⦌ := ComposableArrows.mk₁ (AsSmall.up.map (Quiver.Hom.op r))
              let H := completedChartAugmentationCylinder K Y
              let l := displayedConeLeg (completedChartCone K q) (completedChartCone_base K Y hq) rfl
              let E := completedChartConePostnikovIso K j t Y ht (q := q) s (comparison j)
              homMk ((Edge.mk' e).map (mappingSpaceDiagram (discreteMappingDiagram K Y))) ≫
                  homMk (homEdge H (C.δ 0 e)) ≫ homMk (l (C.δ 0 e)) ≫ E.hom =
                homMk (homEdge H (C.δ 1 e)) ≫ homMk (l (C.δ 1 e)) ≫ E.hom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The original strict moving collapse survives in the square at both test
vertices. The split apex readback in the square is the one intertwining the
actual named bounded comparison and the native split comparison edge. -/
theorem exists_chartSelectedPostnikov_moving (L : Type u) [Field L] [IsSepClosed L]
    (a : ChartGeneratedStrict (twoFields L)) (i : Two.{u})
    (x : ((originalSummandDiagram (twoFields L) i).obj a.obj).obj (op ⦋0⦌))
    (comparison : ∀ j : (Δ[1] : SSet.{u + 1}) ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet,
      ChartBoundedPostnikovComparison (twoFields L) j :=
        chartBoundedPostnikovIsoDiscrete (twoFields L)) :
    ChartPostnikovMovingSquare L a comparison := by
  let K := twoFields L
  let Y := discreteKan Two.{u}
  obtain ⟨q, hq, hc, d, s, f, hd, _⟩ := exists_disjointSplitApexReadback K Y
  obtain ⟨b, r, z, w, hne, he⟩ := exists_chartAffineMovingRefinement K a i x
  obtain ⟨j, hj, hn, _, _⟩ := twoSummandSwap_boundedPostnikovComparison L
  let C := nerve (AsSmall.{u + 1} (ChartGeneratedStrict K)ᵒᵖ)
  let e : C _⦋1⦌ := ComposableArrows.mk₁ (AsSmall.up.map (Quiver.Hom.op r))
  refine ⟨q, hq, d, s, f, hc, hd, b, r, z, w, hne, he, j, hj, hn, fun t ↦ ?_⟩
  have ht := (congrArg (fun g ↦ g.app (op ⦋0⦌) t) hj).trans (swapTest_vertex L t)
  exact ⟨ht, completedChartAugmentation_selectedPostnikovSquare K j t Y ht hq s (Edge.mk' e) (comparison j)⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
