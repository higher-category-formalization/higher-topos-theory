module

public import HigherToposTheory.Chapter7.DisjointEtaleChartCalibratedNaturality
public import Examples.DisjointEtaleChartCalibratedSwap
import all Examples.DisjointEtaleLabeledSwap
import all Examples.DisjointEtaleDiscretePostnikovMoving
import HigherToposTheory.Chapter7.HypercoverDisplayedColimit

/-! The moving coefficient is the component map of the scheme swap. -/

public noncomputable section

open CategoryTheory Opposite SSet
open HigherToposTheory.ToposShape
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false

/-- The actual interval edge sends the identity point to the swap point.
Transporting each projected endpoint back to the two-summand space recovers
distinct legs of the fixed comparison in Pro(S), at both original labels. -/
theorem chartLabeledIsoShape_calibrated_swap_edge (L : Type u) [Field L] :
    let b := twoSummandSwapTest L
    let k : (Δ[1] : SSet.{u+1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let l : (Δ[1] : SSet.{u+1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    let d := spaces.ofKan (discreteKan Two.{u})
    let g := (chartLabeledIsoShape Two.{u}).hom
    let gSwap := (mapHomotopyCategory spacesToProSpaces).map (swapClassIso L).hom ≫ g
    ∃ (e : Edge k l) (h : b.app (op ⦋0⦌) k = d) (j : b.app (op ⦋0⦌) l = d),
      let f := eqToHom (congrArg HomotopyCategory.mk h.symm)
      let p := chartCalibratedPoint Two.{u} b k f
      let q := p ≫ homMk ((edgeULiftUp e).map (chartLiftedSectionDiagram Two.{u} b))
      e.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u+1})) ∧
      f ≫ homMk (e.map b) ≫ eqToHom (congrArg HomotopyCategory.mk j) = (swapClassIso L).hom ∧
      q = chartCalibratedPoint Two.{u} b l
        ((swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk j.symm)) ∧
      ∀ i : Two.{u},
        let s := p ≫ chartValueLiftFunctor.{u}.map (chartSectionProjection i _) ≫
          chartValueLiftFunctor.{u}.map (eqToHom (congrArg HomotopyCategory.mk h))
        let t := q ≫ chartValueLiftFunctor.{u}.map (chartSectionProjection i _) ≫
          chartValueLiftFunctor.{u}.map (eqToHom (congrArg HomotopyCategory.mk j))
        s = chartProLegReadback g i ∧ t = chartProLegReadback gSwap i ∧ s ≠ t := by
  intro b k l d g gSwap
  let e : Edge k l := Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u+1})))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const])
  obtain ⟨h, hs⟩ := chartLabeledIsoShape_calibrated_swap L k
  obtain ⟨j, ht⟩ := chartLabeledIsoShape_calibrated_swap L l
  have he : (e.map b).edge = (spacesEdgeOfHom (swapDiscrete L)).edge := by
    rw [Edge.map_edge, show e.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u+1})) from rfl,
      ← SSet.yonedaEquiv_comp, Category.id_comp]
    exact Equiv.apply_symm_apply _ _
  have ha : homMk (e.map b) = eqToHom (congrArg HomotopyCategory.mk h) ≫
      (swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk j.symm) :=
    HypercoverDisplayedColimit.homMk_transport _ _ he
  have hf : eqToHom (congrArg HomotopyCategory.mk h.symm) ≫ homMk (e.map b) =
      (swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk j.symm) := by
    rw [ha, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ⟨e, h, j, rfl, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hf, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · rw [chartCalibratedPoint_edge, hf]
  · intro i
    dsimp only
    rw [chartCalibratedPoint_edge, hf]
    have a := (hs i).2.1.symm
    have c := (ht i).1.symm
    exact ⟨a, c, fun hst ↦ (hs i).2.2 (c.symm.trans (hst.symm.trans a))⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
