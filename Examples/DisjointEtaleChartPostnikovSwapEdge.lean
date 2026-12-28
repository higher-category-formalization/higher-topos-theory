module

public import HigherToposTheory.Chapter7.DisjointEtaleChartPostnikovEdge
public import Examples.DisjointEtaleChartCalibratedEdge
import all Examples.DisjointEtaleDiscretePostnikovMoving

/-! Calibrated sections on the original restricted Postnikov swap. -/

public noncomputable section

open CategoryTheory Opposite SSet
open HigherToposTheory.ToposShape
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800

/-- The original scheme test restricted using its discrete truncation proof. -/
def chartSwapTruncated (L : Type u) [Field L] :
    (Δ[1] : SSet.{u+1}) ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet :=
  Subcomplex.lift (twoSummandSwapTest L)
    (range_le_fullSubcategory_of_vertices _ _ (swapTest_truncated L))

theorem chartSwapTruncated_ι (L : Type u) [Field L] :
    chartSwapTruncated L ≫ (finitelyTruncatedObjects spaces.{u}).ι = twoSummandSwapTest L :=
  Subcomplex.lift_ι _ _

/-- The bounded mapping edge on the original truncated swap takes the
transported identity point to the transported swap point.
Transporting each projected endpoint back to the two-summand space recovers
distinct legs of the fixed comparison in Pro(S), at both original labels. -/
theorem chartCalibratedPostnikov_swap_edge (L : Type u) [Field L] [IsSepClosed L] :
    let b := chartSwapTruncated L ≫ (finitelyTruncatedObjects spaces.{u}).ι
    let j : (Δ[1] : SSet.{u+1}) ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet :=
      chartSwapTruncated L
    let M := boundedMappingFunctor (smallAffineTopology (twoFields L)) (smallAffineTerminal (twoFields L))
    let k : (Δ[1] : SSet.{u+1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let l : (Δ[1] : SSet.{u+1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    let d := spaces.ofKan (discreteKan Two.{u})
    let g := (chartLabeledIsoShape Two.{u}).hom
    let gSwap := (mapHomotopyCategory spacesToProSpaces).map (swapClassIso L).hom ≫ g
    ∃ (e : Edge k l) (h : b.app (op ⦋0⦌) k = d) (h₁ : b.app (op ⦋0⦌) l = d),
      let f := eqToHom (congrArg HomotopyCategory.mk h.symm)
      let p := chartCalibratedPoint Two.{u} b k f
      let q := p ≫ homMk ((edgeULiftUp e).map (chartLiftedSectionDiagram Two.{u} b))
      e.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u+1})) ∧
      f ≫ homMk (e.map b) ≫ eqToHom (congrArg HomotopyCategory.mk h₁) = (swapClassIso L).hom ∧
      q = chartCalibratedPoint Two.{u} b l
        ((swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk h₁.symm)) ∧
      p ≫ chartValueLiftFunctor.{u}.map (chartSectionToPostnikov (twoFields L) j k) ≫
          chartValueLiftFunctor.{u}.map (homMk (e.map (b ≫ M))) =
        q ≫ chartValueLiftFunctor.{u}.map (chartSectionToPostnikov (twoFields L) j l) ∧
      ∀ i : Two.{u},
        let s := p ≫ chartValueLiftFunctor.{u}.map (chartSectionProjection i _) ≫
          chartValueLiftFunctor.{u}.map (eqToHom (congrArg HomotopyCategory.mk h))
        let t := q ≫ chartValueLiftFunctor.{u}.map (chartSectionProjection i _) ≫
          chartValueLiftFunctor.{u}.map (eqToHom (congrArg HomotopyCategory.mk h₁))
        s = chartProLegReadback g i ∧ t = chartProLegReadback gSwap i ∧ s ≠ t := by
  intro b j M k l d g gSwap
  have hs := chartLabeledIsoShape_calibrated_swap_edge L
  rw [← chartSwapTruncated_ι L] at hs
  obtain ⟨e, h, h₁, he, hf, hq, hi⟩ := hs
  refine ⟨e, h, h₁, he, hf, hq, ?_, hi⟩
  rw [chartCalibratedPoint_edge]
  exact chartCalibratedPoint_postnikov_edge (twoFields L) j e
    (eqToHom (congrArg HomotopyCategory.mk h.symm))

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
