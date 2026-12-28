module

public import HigherToposTheory.Chapter7.DisjointEtaleChartMappingClass
public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
public import HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter7.DisjointEtaleChartSingularMate

/-! Point evaluation in the actual value lift of the original chart
section diagram. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "H" => SimplicialGeometricHomotopyCategory

/-- Apply the actual value universe lift after lifting the test index. -/
abbrev chartValueLiftFunctor :=
  homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙
    mapHomotopyCategory spacesValueUniverseLift.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem chartValueLift_point :
    chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})) =
      HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) := by
  change HomotopyCategory.mk (spacesValueUniverseLift.{u}.app (op ⦋0⦌)
    (ULift.up (spaces.ofKan onePointSpace.{u}))) = _
  rw [spacesValueUniverseLift_vertex]
  simp only [spaces.vertexEquiv_ofKan, liftKanObj, ite_true]

private def chartValueLiftFullyFaithful : chartValueLiftFunctor.{u}.FullyFaithful :=
  (homotopyCategoryULiftEquivalence.{u + 2} spaces.{u}).symm.fullyFaithfulFunctor.comp
    spacesValueUniverseLift_isFullyFaithful.{u}.ordinary.some

/-- Lift a point of a test by applying the actual lift to its class and
using the prescribed receiving point of the classifier. -/
def chartLiftedPointEquiv (y : spaces.{u} _⦋0⦌) :
    (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ HomotopyCategory.mk y) ≃
      (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
        chartValueLiftFunctor.{u}.obj (HomotopyCategory.mk y)) :=
  chartValueLiftFullyFaithful.homEquiv.trans
    ((eqToIso chartValueLift_point).homCongr (Iso.refl _))

/-- Reading a lifted point commutes with the actual lift of a test arrow. -/
theorem chartLiftedPointEquiv_comp {y z : spaces.{u} _⦋0⦌}
    (v : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ HomotopyCategory.mk y)
    (m : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) :
    chartLiftedPointEquiv z (v ≫ m) =
      chartLiftedPointEquiv y v ≫ chartValueLiftFunctor.{u}.map m := by
  simp only [chartLiftedPointEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
    Iso.homCongr_apply, eqToIso.inv, Iso.refl_hom, Category.comp_id, Functor.map_comp,
    Category.assoc]

/-- The one-point classes of the singular section model correspond to
points of the literal value-lifted chart section vertex. -/
def chartSingularSectionLiftEquiv (I : Type u) (y : spaces.{u} _⦋0⦌) :
    let p := spaces.ofKan onePointSpace.{u}
    let z := (chartSectionsFunctor I).app (op ⦋0⦌) y
    (𝟙_ H ⟶ (Q).obj (printedYonedaObject p ⟶[SSet.{u + 1}] printedYonedaObject z)) ≃
      (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) ⟶
        HomotopyCategory.mk (((SSet.uliftFunctor.{u + 2, u + 1}).map (chartSectionsFunctor I) ≫
          spacesValueUniverseLift.{u}).app (op ⦋0⦌) (ULift.up y))) :=
  let z := (chartSectionsFunctor I).app (op ⦋0⦌) y
  (singularMappingPointEquiv (spaces.ofKan onePointSpace.{u}) z).trans (chartLiftedPointEquiv z)

/-- The actual singular unit sends the original discrete corepresented
class to the indicated labeled point of the lifted section model. -/
theorem chartSingularSectionLift_coordinate {I : Type u} (i : I) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y) :
    let p := spaces.ofKan onePointSpace.{u}
    let x := (chartSectionsLeft I).app (op ⦋0⦌) p
    chartSingularSectionLiftEquiv I y
        ((singularMappingPointEquiv x y).symm
          ((chartSectionsUnitReadback I).hom ≫ (chartLabeledDiscreteIso I).hom ≫ f) ≫
          (Q).map (unitMappingSpaceMap (chartSectionsUnit I) p y)) ≫
        chartValueLiftFunctor.{u}.map (chartSectionProjection i y) =
      chartLiftedPointEquiv y (homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
        onePointSpace.{u} ⟶ discreteKan I)) ≫ f) := by
  change chartLiftedPointEquiv _ (chartDiscreteSingularMate I y f) ≫ _ = _
  rw [← chartLiftedPointEquiv_comp, chartDiscreteSingularMate_coordinate]

/-- The same formula holds for the evaluated coherent class on any
original test diagram. -/
theorem chartSectionMappingComparison_lifted_coordinate {I : Type u} (i : I)
    {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    let y := b.app (op ⦋0⦌) k
    chartLiftedPointEquiv _ (chartMappingClassPointAction I y (chartSectionMappingEvaluation I b k) f) ≫
        chartValueLiftFunctor.{u}.map (chartSectionProjection i y) =
      chartLiftedPointEquiv y (homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
        onePointSpace.{u} ⟶ discreteKan I)) ≫ f) := by
  dsimp only
  rw [← chartLiftedPointEquiv_comp, chartSectionMappingComparison_coordinate]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
