module

public import HigherToposTheory.Chapter7.DisjointEtaleChartSectionGeometricMate
public import Examples.DisjointEtaleLabeledSwap
import all Examples.DisjointEtaleLabeledSwap
import all Examples.DisjointEtaleDiscretePostnikovMoving

/-! Evaluate the native chart-section mate on the actual scheme swap. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

/-- The native section determined by the genuine scheme swap has the moved
label in the original coordinate at each summand. -/
theorem chartSectionMate_swap_coordinate (L : Type u) [Field L] (i : Two.{u}) :
    let j := component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
      (default : GeometricPointEtale.base L)))
    let y := spaces.ofKan (discreteKan Two.{u})
    chartDiscreteSectionMate Two.{u} y (swapClassIso L).hom ≫ chartSectionProjection i y =
      homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint j) :
        onePointSpace.{u} ⟶ discreteKan Two.{u})) := by
  dsimp only
  rw [chartDiscreteSectionMate_coordinate]
  change homMk (spacesEdgeOfHom (labelPoint i)) ≫
      homMk (spacesEdgeOfHom (swapDiscrete L)) = homMk (spacesEdgeOfHom (labelPoint (componentSwap L i)))
  rw [← homMk_spacesEdgeOfHom_comp, labelPoint_swap]

/-- The swap and identity give different section coordinates at each
original geometric summand. -/
theorem chartSectionMate_swap_moves (L : Type u) [Field L] (i : Two.{u}) :
    let y := spaces.ofKan (discreteKan Two.{u})
    chartDiscreteSectionMate Two.{u} y (swapClassIso L).hom ≫ chartSectionProjection i y ≠
      chartDiscreteSectionMate Two.{u} y (𝟙 _) ≫ chartSectionProjection i y := by
  dsimp only
  rw [chartSectionMate_swap_coordinate, chartDiscreteSectionMate_coordinate, Category.comp_id]
  intro h
  exact swap_moves_component L i (labelPoint_class_injective h)

/-- The enriched adjunction-derived map itself sends the genuine swap to
the moved label at each native coordinate. -/
theorem chartSectionGeometricMate_swap_coordinate (L : Type u) [Field L] (i : Two.{u}) :
    let j := component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
      (default : GeometricPointEtale.base L)))
    let y := spaces.ofKan (discreteKan Two.{u})
    chartHomPointEquiv (spaces.ofKan onePointSpace.{u}) ((chartSectionsFunctor Two.{u}).app (op ⦋0⦌) y)
        ((chartHomPointEquiv (chartPointColimit Two.{u}) y).symm
          ((chartLabeledDiscreteIso Two.{u}).hom ≫ (swapClassIso L).hom) ≫
          chartPointSectionGeometricMate Two.{u} y) ≫ chartSectionProjection i y =
      homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint j) :
        onePointSpace.{u} ⟶ discreteKan Two.{u})) := by
  dsimp only
  rw [chartPointSectionGeometricMate_label]
  change homMk (spacesEdgeOfHom (labelPoint i)) ≫
      homMk (spacesEdgeOfHom (swapDiscrete L)) = homMk (spacesEdgeOfHom (labelPoint (componentSwap L i)))
  rw [← homMk_spacesEdgeOfHom_comp, labelPoint_swap]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
