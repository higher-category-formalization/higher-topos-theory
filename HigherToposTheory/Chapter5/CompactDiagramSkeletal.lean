module

public import HigherToposTheory.Chapter5.CompactDiagramCoproducts
public import HigherToposTheory.Chapter5.CorepresentingTowerComparison
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import all HigherToposTheory.Chapter5.CompactDiagramShapes

public section

open CategoryTheory Limits Opposite MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- On the actual skeletal tower, the comparison over a single filtered cone
follows from the comparisons on that cone's original skeletal restrictions. -/
theorem geometric_corepresentingDiagramSkeleton {C K : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 < κ) (p : K ⟶ C) {L : SSet.{u}}
    (hL : IsKappaFiltered L κ) (c : simplicialRightCone L ⟶ (ihom K).obj C)
    (h : ∀ n : ℕ, simplicialGeometricWeakEquivalences (corepresentingConeComparison
      (diagramPoint p ≫ (pre ((relativeCellComplex K).incl.app n)).app C)
      (c ≫ (pre ((relativeCellComplex K).incl.app n)).app C)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison (diagramPoint p) c).left := by
  let d := (diagramCategories C).mapCone (Cocone.mk K (relativeCellComplex K).incl).op
  let : d.pt.Quasicategory := quasicategory_ihom K C
  have hd : IsLimit d := diagramSkeletonLimit K C
  have hF (n : ℕ) : (((diagramSkeletons K).op ⋙ diagramCategories C).obj (op n)).Quasicategory :=
    quasicategory_ihom _ _
  have hFib (n : ℕ) : InnerFibration
      (((diagramSkeletons K).op ⋙ diagramCategories C).map (homOfLE (Nat.le_add_right n 1)).op) :=
    ((quasicategoryIsofibrations_iff _).1 (categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations_diagramSkeletonMap K C _))).1
  exact geometric_corepresentingTower d hd hF hFib (diagramPoint p) c hL hκ h


end
end HigherToposTheory
