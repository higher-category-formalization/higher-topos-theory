module

public import HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaPoints
import all HigherToposTheory.Chapter7.DisjointEtaleChartValueLiftPoints
import all HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaPoints

/-! The actual small Yoneda source and literal lifted section target
have the same one-point action as the checked chart cylinder class. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

local notation "Q" => toSimplicialGeometricHomotopyCategory

/-- The source vertex used by the fixed chart adjunction, before its
canonical readback to the actual colimit of chart points. -/
abbrev chartSmallYonedaSource (I : Type u) :=
  (chartSectionsLeft I).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})

/-- Send a point in the literal small Yoneda value through the original
singular unit map to the point of the literal lifted section value. -/
def chartSmallYonedaSectionPoint (I : Type u) (y : spaces.{u} _⦋0⦌)
    (c : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
      HomotopyCategory.mk ((chartSmallYonedaModel (chartSmallYonedaSource I)).app (op ⦋0⦌) y)) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
      chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk ((chartSectionsFunctor I).app (op ⦋0⦌) y)) :=
  chartSingularSectionLiftEquiv I y
    (chartSmallYonedaToSingularPoints _ y c ≫ (Q).map
      (unitMappingSpaceMap (chartSectionsUnit I) (spaces.ofKan onePointSpace.{u}) y))

/-- The point from the original finite discrete corepresentable, transported
through the labeled point colimit and the actual chart adjunction readback. -/
def chartSmallYonedaDiscretePoint (I : Type u) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
      HomotopyCategory.mk ((chartSmallYonedaModel (chartSmallYonedaSource I)).app (op ⦋0⦌) y) :=
  (chartSmallYonedaClassEquiv _ y).symm
    ((chartSectionsUnitReadback I).hom ≫ (chartLabeledDiscreteIso I).hom ≫ f)

set_option backward.isDefEq.respectTransparency false in
/-- The two model transports give exactly the chart cylinder's evaluated
point map on every vertex of the original test family. -/
theorem chartSmallYonedaSectionPoint_evaluation (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    let y := b.app (op ⦋0⦌) k
    chartSmallYonedaSectionPoint I y (chartSmallYonedaDiscretePoint I y f) =
      chartLiftedPointEquiv _
        (chartMappingClassPointAction I y (chartSectionMappingEvaluation I b k) f) := by
  dsimp only
  rw [chartSectionMappingComparison_point, ← chartDiscreteSingularMate_eq]
  let y := b.app (op ⦋0⦌) k
  let p := spaces.ofKan onePointSpace.{u}
  let E := chartSmallYonedaToSingularPoints (chartSmallYonedaSource I) y
  let F := singularMappingPointEquiv (chartSmallYonedaSource I) y
  let m := (chartSectionsUnitReadback I).hom ≫ (chartLabeledDiscreteIso I).hom ≫ f
  change chartSingularSectionLiftEquiv I y
      (E ((E.trans F).symm m) ≫ (Q).map (unitMappingSpaceMap (chartSectionsUnit I) p y)) =
    chartLiftedPointEquiv _ (chartDiscreteSingularMate I y f)
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The point of each labeled chart leg is the actual lift of that point
inclusion followed by the original test class. -/
theorem chartSmallYonedaSectionPoint_coordinate {I : Type u} (i : I)
    {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    let y := b.app (op ⦋0⦌) k
    chartSmallYonedaSectionPoint I y (chartSmallYonedaDiscretePoint I y f) ≫
      chartValueLiftFunctor.{u}.map (chartSectionProjection i y) =
      chartLiftedPointEquiv y (homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
        onePointSpace.{u} ⟶ discreteKan I)) ≫ f) := by
  dsimp only
  rw [chartSmallYonedaSectionPoint_evaluation I b k]
  exact chartSectionMappingComparison_lifted_coordinate i b k f

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
