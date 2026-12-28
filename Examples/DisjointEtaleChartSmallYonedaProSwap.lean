module

public import HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaProLegs
public import Examples.DisjointEtaleChartSmallYonedaSwap

/-! The moving original test gives the same lifted coordinates when read
through the fixed labeled comparison in Pro(S). -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.ToposShape
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

/-- The fixed labeled Pro(S) comparison reads back the actual lifted chart
coordinates of the swap and the identity, and distinguishes them at each
original label at either moving test vertex. -/
theorem chartLabeledIsoShape_smallYoneda_swap (L : Type u) [Field L]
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
          chartSmallYonedaSectionPoint Two.{u} y (chartSmallYonedaDiscretePoint Two.{u} y f) ≫
            chartValueLiftFunctor.{u}.map (chartSectionProjection i y) ≫
            chartValueLiftFunctor.{u}.map t
        chartProLegReadback gSwap i =
            s ((swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk h.symm)) ∧
          chartProLegReadback g i = s (eqToHom (congrArg HomotopyCategory.mk h.symm)) ∧
          chartProLegReadback gSwap i ≠ chartProLegReadback g i := by
  obtain ⟨h, hs⟩ := chartSmallYonedaSectionPoint_swap L k
  refine ⟨h, fun i ↦ ?_⟩
  dsimp only
  let b := twoSummandSwapTest L
  let y := b.app (op ⦋0⦌) k
  let d := HomotopyCategory.mk (spaces.ofKan (discreteKan Two.{u}))
  let g := (chartLabeledIsoShape Two.{u}).hom
  let t := eqToHom (congrArg HomotopyCategory.mk h)
  let u := eqToHom (congrArg HomotopyCategory.mk h.symm)
  have htest (f : d ⟶ d) :
      chartProLegReadback ((mapHomotopyCategory spacesToProSpaces).map f ≫ g) i =
        chartSmallYonedaSectionPoint Two.{u} y (chartSmallYonedaDiscretePoint Two.{u} y (f ≫ u)) ≫
          chartValueLiftFunctor.{u}.map (chartSectionProjection i y) ≫ chartValueLiftFunctor.{u}.map t := by
    rw [chartProLegReadback_map, ← Category.assoc]
    rw [chartSmallYonedaSectionPoint_coordinate i b k, ← chartLiftedPointEquiv_comp]
    simp only [Category.assoc, t, u, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hSwap := htest (swapClassIso L).hom
  have hid : (mapHomotopyCategory spacesToProSpaces).map (𝟙 d) ≫ g = g :=
    (congrArg (· ≫ g) ((mapHomotopyCategory spacesToProSpaces).map_id _)).trans (Category.id_comp _)
  have hId := (congrArg (chartProLegReadback (I := Two.{u}) · i) hid.symm).trans (htest (𝟙 d))
  have hcomp := congrArg
    (fun f ↦ chartSmallYonedaSectionPoint Two.{u} y (chartSmallYonedaDiscretePoint Two.{u} y f) ≫
      chartValueLiftFunctor.{u}.map (chartSectionProjection i y) ≫ chartValueLiftFunctor.{u}.map t)
    (Category.id_comp u)
  replace hId := hId.trans hcomp
  exact ⟨hSwap, hId, fun he ↦ (hs i).2 (hSwap.symm.trans (he.trans hId))⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
