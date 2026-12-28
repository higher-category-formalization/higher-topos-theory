module

public import HigherToposTheory.Chapter7.DisjointEtaleChartCoherentTargetProLegs
public import Examples.DisjointEtaleChartSmallYonedaProSwap

/-! The moving original test gives the same lifted coordinates when read
through the coherent target composite and the fixed labeled comparison in Pro(S). -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.ToposShape
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

/-- The fixed labeled Pro(S) comparison reads back the actual lifted chart
coordinates of the swap and the identity, and distinguishes them at each
original label at either moving test vertex. -/
theorem chartLabeledIsoShape_coherentUnit_swap (L : Type u) [Field L]
    (k : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    let b := twoSummandSwapTest L
    let y := b.app (op ⦋0⦌) k
    let d := spaces.ofKan (discreteKan Two.{u})
    let g := (chartLabeledIsoShape Two.{u}).hom
    let gSwap := (mapHomotopyCategory spacesToProSpaces).map (swapClassIso L).hom ≫ g
    ∃ h : y = d,
      ∀ i : Two.{u},
        let t := eqToHom (congrArg HomotopyCategory.mk h)
        let s (f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk y) :=
          chartCoherentLiftedUnitPoint Two.{u} b k f ≫
            chartValueLiftFunctor.{u}.map (chartSectionProjection i y) ≫
            chartValueLiftFunctor.{u}.map t
        chartProLegReadback gSwap i =
            s ((swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk h.symm)) ∧
          chartProLegReadback g i = s (eqToHom (congrArg HomotopyCategory.mk h.symm)) ∧
          chartProLegReadback gSwap i ≠ chartProLegReadback g i := by
  simpa only [chartCoherentLiftedUnitPoint_smallYoneda] using
    chartLabeledIsoShape_smallYoneda_swap L k

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
