module

public import HigherToposTheory.Chapter7.DisjointEtaleChartCalibratedComparison
import all HigherToposTheory.Chapter7.DisjointEtaleChartSectionMate
import all HigherToposTheory.Chapter7.DisjointEtaleChartCoherentTarget
import all HigherToposTheory.Chapter7.DisjointEtaleChartPairingSourceBoundary

/-! Coefficient edges of the calibrated comparison on the original chart. -/

public noncomputable section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false

variable (I : Type u) {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) {k l : K _⦋0⦌}

private theorem calibratedMate
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    chartCalibratedPoint I b k f =
      chartLiftedPointEquiv _ (chartDiscreteSectionMate I _ f) := by
  rw [chartCalibratedPoint_eq, chartPairedLiftedPoint_eq,
    chartCoherentLiftedUnitPoint_evaluation, chartSectionMappingComparison_point]

/-- Following the actual lifted section edge gives the calibrated point of
the postcomposite in the same test family. -/
theorem chartCalibratedPoint_edge (e : Edge k l)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    chartCalibratedPoint I b k f ≫ homMk ((edgeULiftUp e).map (chartLiftedSectionDiagram I b)) =
      chartCalibratedPoint I b l (f ≫ homMk (e.map b)) := by
  have h : homMk ((edgeULiftUp e).map (chartLiftedSectionDiagram I b)) =
      chartValueLiftFunctor.{u}.map (homMk (e.map (b ≫ chartSectionsFunctor I))) := by
    rw [Functor.comp_map, homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
    rfl
  rw [calibratedMate, calibratedMate, h, ← chartLiftedPointEquiv_comp]
  congr 1
  simp only [chartDiscreteSectionMate, chartPointSectionMate, Equiv.trans_apply,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id, ← Category.assoc]
  let a := HypercoverDisplayedColimit.spaceColimitSectionAdjunction (chartIndex I)
  let m := (eqToIso (congrArg HomotopyCategory.mk (chartDiagonalPoint_apex I))).hom ≫
    (chartLabeledDiscreteIso I).hom ≫ f
  have h₁ := a.homEquiv_naturality_right (X := (hoDiagonal I).obj pointObj) m (homMk (e.map b))
  have h₂ := (chartSectionAdjunction I).homEquiv_naturality_right (X := pointObj)
    (a.homEquiv ((hoDiagonal I).obj pointObj) _ m) ((hoDiagonal I).map (homMk (e.map b)))
  dsimp only [m, a] at h₁ h₂
  simp only [← Category.assoc] at h₁ h₂
  erw [h₁, h₂]
  simp only [hoDiagonal, mapHomotopyCategory_map_homMk]
  rfl

/-- On each original label the same edge acts by postcomposition after
projection to the source coordinate. -/
theorem chartCalibratedPoint_edge_projection {I : Type u} (i : I) (e : Edge k l)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    chartCalibratedPoint I b k f ≫ homMk ((edgeULiftUp e).map (chartLiftedSectionDiagram I b)) ≫
        chartValueLiftFunctor.{u}.map (chartSectionProjection i (b.app (op ⦋0⦌) l)) =
      chartCalibratedPoint I b k f ≫
        chartValueLiftFunctor.{u}.map (chartSectionProjection i (b.app (op ⦋0⦌) k)) ≫
        chartValueLiftFunctor.{u}.map (homMk (e.map b)) := by
  rw [← Category.assoc, chartCalibratedPoint_edge, calibratedMate, calibratedMate,
    ← Category.assoc, ← chartLiftedPointEquiv_comp, ← chartLiftedPointEquiv_comp,
    ← chartLiftedPointEquiv_comp, chartDiscreteSectionMate_coordinate,
    chartDiscreteSectionMate_coordinate, Category.assoc]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
