module

public import HigherToposTheory.Chapter7.DisjointEtaleChartMappingClass
public import Examples.DisjointEtaleChartSectionSwap
public import Examples.DisjointEtaleDiscretePostnikovMoving
import all Examples.DisjointEtaleChartPostnikovMoving

/-! The evaluated class of the chart section comparison at both ends of
the actual two-summand scheme-swap test. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

/-- At either test vertex, the actual evaluated class sends each original
label to its image under the scheme swap, distinguishing it from the identity. -/
theorem chartSectionMappingComparison_swap (L : Type u) [Field L]
    (k : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    let b := twoSummandSwapTest L
    let y := b.app (op ⦋0⦌) k
    ∃ h : y = spaces.ofKan (discreteKan Two.{u}),
      ∀ i : Two.{u},
        let j := component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
          (default : GeometricPointEtale.base L)))
        let m := chartSectionMappingEvaluation Two.{u} b k
        let output := chartMappingClassPointAction Two.{u} y m
          ((swapClassIso L).hom ≫ eqToHom (congrArg HomotopyCategory.mk h.symm)) ≫
            chartSectionProjection i y ≫ eqToHom (congrArg HomotopyCategory.mk h)
        output = homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint j) :
          onePointSpace.{u} ⟶ discreteKan Two.{u})) ∧
        output ≠ chartMappingClassPointAction Two.{u} y m
          (eqToHom (congrArg HomotopyCategory.mk h.symm)) ≫ chartSectionProjection i y ≫
            eqToHom (congrArg HomotopyCategory.mk h) := by
  dsimp only
  refine ⟨swapTest_vertex L k, fun i ↦ ?_⟩
  simp only [← Category.assoc, chartSectionMappingComparison_coordinate]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  constructor
  · simpa only [chartDiscreteSectionMate_coordinate] using chartSectionMate_swap_coordinate L i
  · intro h
    exact chartSectionMate_swap_moves L i (by
      rw [chartDiscreteSectionMate_coordinate, chartDiscreteSectionMate_coordinate, Category.comp_id]
      exact h)

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
