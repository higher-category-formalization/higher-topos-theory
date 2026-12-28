module

public import HigherToposTheory.Chapter7.DisjointEtaleChartSectionUnit
public import HigherToposTheory.Chapter5.AdjointMappingSpaceEvaluation
import all HigherToposTheory.Chapter7.DisjointEtaleChartSectionMate

/-! The original chart-section mate computed in the same singular mapping
spaces as the adjunction's two coherent comparison cylinders. -/

public noncomputable section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

local notation "Q" => toSimplicialGeometricHomotopyCategory

/-- Apply the actual unit mapping-space map after the canonical readback
and the specified finite discrete coproduct comparison. -/
def chartDiscreteSingularMate (I : Type u) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
      HomotopyCategory.mk ((chartSectionsFunctor I).app (op ⦋0⦌) y) :=
  let p := spaces.ofKan onePointSpace.{u}
  singularMappingPointEquiv p ((chartSectionsFunctor I).app (op ⦋0⦌) y)
    ((singularMappingPointEquiv ((chartSectionsLeft I).app (op ⦋0⦌) p) y).symm
      ((chartSectionsUnitReadback I).hom ≫ (chartLabeledDiscreteIso I).hom ≫ f) ≫
      (Q).map (unitMappingSpaceMap (chartSectionsUnit I) p y))

set_option backward.isDefEq.respectTransparency false in
/-- The singular-space comparison acts on points by the original native
chart-section mate. -/
theorem chartDiscreteSingularMate_eq (I : Type u) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y) :
    chartDiscreteSingularMate I y f = chartDiscreteSectionMate I y f := by
  unfold chartDiscreteSingularMate
  rw [unitMappingSpaceMap_point]
  symm
  simpa only [chartDiscreteSectionMate, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.symm_inv, Iso.refl_hom, Category.comp_id] using
      chartPointSectionMate_eq_unit I y ((chartLabeledDiscreteIso I).hom ≫ f)

set_option backward.isDefEq.respectTransparency false in
/-- In each original scheme coordinate the compared point is the composite
with the original labeled point inclusion. -/
theorem chartDiscreteSingularMate_coordinate {I : Type u} (i : I) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y) :
    chartDiscreteSingularMate I y f ≫ chartSectionProjection i y =
      homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
        onePointSpace.{u} ⟶ discreteKan I)) ≫ f := by
  rw [chartDiscreteSingularMate_eq, chartDiscreteSectionMate_coordinate]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
