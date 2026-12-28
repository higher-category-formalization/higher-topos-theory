module

public import HigherToposTheory.Chapter7.HypercoverMappingFunctor
import all HigherToposTheory.Chapter7.ClassicalEtaleRaisedCoefficientEdge
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedSourceFamily
import all HigherToposTheory.Chapter7.HypercoverCompletedCoefficientPath
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointNaturality

/-! Restriction of the actual product comparison to the original coefficient cylinder. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification CartesianMonoidalCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

/-- The original coefficient edge on the entire bounded refinement index. -/
@[expose] public def coefficientCylinderInProduct {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    BoundedMappingIndex J X ⊗ (Δ[1] : SSet.{u + 1}) ⟶ BoundedMappingIndex J X ⊗ spaces.{u} :=
  BoundedMappingIndex J X ◁ SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge

/-- The chart on the product recovers the literal strict coefficient cylinder at every
original bounded stage and on every simplex of its index. -/
private theorem coefficientChartCylinder {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    coefficientCylinderInProduct J (X := X) f ≫ coefficientToChart J hX =
      (completedCoefficientPath C J X (constantCoefficientDiagram C f)).h := by
  have h := raisedConstantTest_stageZero C hX f
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at h
  unfold coefficientCylinderInProduct coefficientToChart
  rw [whiskerLeft_snd_assoc]
  exact congrArg (snd (BoundedMappingIndex J X) Δ[1] ≫ ·) h

private theorem boundedCompletedHomPair_coefficientCylinder {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    coefficientCylinderInProduct J (X := X) f ≫
        boundedCompletedHomPair C J X (stageProjection J (X := X)) (coefficientToChart J hX) =
      (boundedCompletedHomPath C J X (completedCoefficientPath C J X
        (constantCoefficientDiagram C f))).h := by
  let L := coefficientCylinderInProduct J (X := X) f
  change L ≫ lift
      (coefficientToChart J hX ≫ dualCoefficientLabel C)
      (stageProjection J (X := X) ≫ boundedRaisedHomProjection C J X) = _
  rw [comp_lift]
  have hP : L ≫ stageProjection J (X := X) = fst (BoundedMappingIndex J X) Δ[1] :=
    whiskerLeft_fst _ _
  rw [← Category.assoc (f := L) (g := coefficientToChart J hX),
    ← Category.assoc (f := L) (g := stageProjection J (X := X)), hP,
    coefficientChartCylinder]
  rfl

end

end HigherToposTheory.HoyoisTestSpaceNaturality
