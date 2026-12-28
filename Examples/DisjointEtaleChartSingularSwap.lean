module

public import HigherToposTheory.Chapter7.DisjointEtaleChartSingularMate
public import Examples.DisjointEtaleChartSectionSwap

/-! The one-point evaluation of the unit mapping-space comparison at both
original coordinates of the genuine scheme swap. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

/-- The singular model of the actual unit sends each coordinate of the
genuine scheme swap to the point labeled by the other summand. -/
theorem chartDiscreteSingularMate_swap_coordinate (L : Type u) [Field L] (i : Two.{u}) :
    let j := component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
      (default : GeometricPointEtale.base L)))
    let y := spaces.ofKan (discreteKan Two.{u})
    chartDiscreteSingularMate Two.{u} y (swapClassIso L).hom ≫ chartSectionProjection i y =
      homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint j) :
        onePointSpace.{u} ⟶ discreteKan Two.{u})) := by
  dsimp only
  rw [chartDiscreteSingularMate_eq]
  exact chartSectionMate_swap_coordinate L i

/-- The point map of the singular comparison distinguishes the swap from
the identity at each original chart coordinate. -/
theorem chartDiscreteSingularMate_swap_moves (L : Type u) [Field L] (i : Two.{u}) :
    let y := spaces.ofKan (discreteKan Two.{u})
    chartDiscreteSingularMate Two.{u} y (swapClassIso L).hom ≫ chartSectionProjection i y ≠
      chartDiscreteSingularMate Two.{u} y (𝟙 _) ≫ chartSectionProjection i y := by
  dsimp only
  rw [chartDiscreteSingularMate_eq, chartDiscreteSingularMate_eq]
  exact chartSectionMate_swap_moves L i

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
