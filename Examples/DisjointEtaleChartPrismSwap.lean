module

import HigherToposTheory.Chapter7.DisjointEtaleChartStrictSourcePrism
import Examples.DisjointEtaleChartPairedProSwap

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

private theorem swapVertexEq (L : Type u) [Field L]
    (k : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    (twoSummandSwapTest L).app (op ⦋0⦌) k = spaces.ofKan (discreteKan Two.{u}) :=
  (chartLabeledIsoShape_pairedUnit_swap L k).choose

private noncomputable def swapArrow (L : Type u) [Field L]
    (k : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    HomotopyCategory.mk (chartSmallYonedaSource Two.{u}) ⟶
      HomotopyCategory.mk ((twoSummandSwapTest L).app (op ⦋0⦌) k) :=
  (chartSectionsUnitReadback Two.{u}).hom ≫ (chartLabeledDiscreteIso Two.{u}).hom ≫
    (swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk (swapVertexEq L k).symm)

local notation "Q" => toSimplicialGeometricHomotopyCategory

example (L : Type u) [Field L] (k : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    let x := chartSmallYonedaSource Two.{u}
    let y := (twoSummandSwapTest L).app (op ⦋0⦌) k
    ∃ e : Edge x y, homMk e = swapArrow L k ∧
      singularMappingEdgeClass (opEdge e) ≫ (Q).map (chartOppositeClassifierHomMap Two.{u} y) ≫
        (Q).map (chartOppositeCounitNormalizedMap Two.{u} y) ≫
          (Q).map (chartOppositeCounitSingularHomTransport Two.{u} y) =
        singularMappingEdgeClass e ≫ (Q).map (chartDirectCounitKanMap Two.{u} y).hom := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (swapArrow L k)
  exact ⟨e, he, chartDirectOppositePrismVerticals_edge Two.{u} e⟩
