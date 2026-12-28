module

public import HigherToposTheory.Chapter7.DisjointEtaleChartCoherentTargetProLegs
public import HigherToposTheory.Chapter5.AdjointFunctorPairingEquivalences
import all HigherToposTheory.Chapter5.AdjointFunctorPairingEquivalences
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter7.DisjointEtaleChartSectionUnit
import all HigherToposTheory.Chapter7.DisjointEtaleChartMappingClass
import all HigherToposTheory.Chapter7.DisjointEtaleChartCoherentTarget

/-! The chart adjunction at the actual Book pairing vertex and its direct
cylinder on the original chart tests. -/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false

/-- The paired vertex with the original chart left adjoint, right adjoint,
and the actual unit chosen for the chart. -/
def chartPairedVertex (I : Type u) : (Paired spaces.{u} spaces.{u}) _⦋0⦌ :=
  ⟨pointFamilies (chartSectionsLeft_adjoint I) (chartSectionsUnit I),
    pointFamilies_pointwise _ _ (chartSectionsUnit_isUnit I)⟩

theorem chartPairedVertex_left (I : Type u) :
    leftAt (chartPairedVertex I).val.left (𝟙 _) = chartSectionsLeft I := by
  change leftAt (leftPoint (chartSectionsLeft_adjoint I)) _ = _
  rw [leftAt, leftFamily_leftPoint, ← Category.assoc, atPoint_fst, Category.id_comp]

theorem chartPairedVertex_right (I : Type u) :
    rightAt (chartPairedVertex I).val.right (𝟙 _) = chartSectionsFunctor I := by
  change rightAt (rightPoint (chartSectionsLeft_adjoint I)) _ = _
  rw [rightAt, rightFamily_rightPoint, ← Category.assoc, atPoint_fst, Category.id_comp]

theorem chartPairedVertex_unit (I : Type u) :
    ((chartPairedVertex I).val.unit (𝟙 _)).h = (chartSectionsUnit I).h := by
  change (_ ▷ (Δ[1] : SSet.{u + 1})) ≫ (fst _ _ ▷ _) ≫ (chartSectionsUnit I).h =
    (chartSectionsUnit I).h
  rw [← comp_whiskerRight_assoc, atPoint_fst, id_whiskerRight, Category.id_comp]

/-- The two direct cylinders in the Book paired comparison, restricted
to the original chart point and its actual test family. -/
def chartPairedDirectClass (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :
    chartSectionDiagramObject
      (mappingSpaceDiagram (chartPointDiagram K ≫ opFunctor.map (chartSectionsLeft I)) b) ⟶
      chartSectionDiagramObject (chartDirectSectionDiagram I b) :=
  actionHom (chartSectionsFunctor I) (chartPointDiagram K ≫ opFunctor.map (chartSectionsLeft I)) b ≫
    unitPrecompHom (chartSectionsUnit I) (chartPointDiagram K) (b ≫ chartSectionsFunctor I)

private theorem compLiftedCylinders_eq {K : SSet.{u + 1}}
    {A B B' C : (SSet.uliftFunctor.{u + 2, u + 1}).obj K ⟶ spaces.{u + 1}}
    {h₁ h₂ : (SSet.uliftFunctor.{u + 2, u + 1}).obj (K ⊗ Δ[1]) ⟶ spaces.{u + 1}}
    (h : B = B')
    (e₀ : (SSet.uliftFunctor.{u + 2, u + 1}).map (coherentCylinderEndpoint K 0) ≫ h₁ = A)
    (e₁ : (SSet.uliftFunctor.{u + 2, u + 1}).map (coherentCylinderEndpoint K 1) ≫ h₁ = B)
    (e₂ : (SSet.uliftFunctor.{u + 2, u + 1}).map (coherentCylinderEndpoint K 0) ≫ h₂ = B)
    (e₃ : (SSet.uliftFunctor.{u + 2, u + 1}).map (coherentCylinderEndpoint K 1) ≫ h₂ = C)
    (e₁' : (SSet.uliftFunctor.{u + 2, u + 1}).map (coherentCylinderEndpoint K 1) ≫ h₁ = B')
    (e₂' : (SSet.uliftFunctor.{u + 2, u + 1}).map (coherentCylinderEndpoint K 0) ≫ h₂ = B') :
    liftedCylinderHom h₁ e₀ e₁ ≫ liftedCylinderHom h₂ e₂ e₃ =
      liftedCylinderHom h₁ e₀ e₁' ≫ liftedCylinderHom h₂ e₂' e₃ := by
  subst B'
  rfl

set_option maxHeartbeats 500000 in
/-- The Book pairing uses the very same cylinder class as the checked
chart comparison. Its middle vertex is written with a different grouping
of the opposite left and right adjoints. -/
theorem chartPairedDirectClass_eq (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :
    chartPairedDirectClass I b = (chartSectionMappingComparison I b).hom := by
  change chartPairedDirectClass I b = (chartSectionsUnit I).mappingSpaceCylinderClass _ _
  unfold chartPairedDirectClass actionHom unitPrecompHom
    AdjunctionUnitTransformation.mappingSpaceCylinderClass
  apply compLiftedCylinders_eq
  congr 1

/-- Extend the actual Book pairing component to the literal lifted chart
section value by the checked c56 target comparison. -/
theorem chartPairedDirectClass_lifted (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :
    chartPairedDirectClass I b ≫ (chartCoherentTargetComparison I b).hom =
      (chartCoherentLiftedUnit I b).hom := by
  rw [chartPairedDirectClass_eq]
  rfl

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
