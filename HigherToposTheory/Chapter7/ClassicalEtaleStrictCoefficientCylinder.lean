module

public import HigherToposTheory.Chapter7.HypercoverMappingFunctor
import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientCylinder
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedSourceFamily
import all HigherToposTheory.Chapter7.ClassicalEtaleRaisedCoefficientEdge
import all HigherToposTheory.Chapter7.HypercoverCompletedCoefficientPath
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointNaturality

/-! The restriction of the whole strict Hom chart is the original strict coefficient path. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification CartesianMonoidalCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private abbrev literalStrictCoefficientPath {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  homotopyPostcomp (oppositeStrictPairing C)
    (liftedBoundedCompletedHomPath C J X (completedCoefficientPath C J X
      (constantCoefficientDiagram C f)))

/-- The cylinder of the original coefficient map on the completed strict Hom diagram. -/
public def strictCoefficientCylinder {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (BoundedMappingIndex J X) ⊗
      (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  (literalStrictCoefficientPath J (X := X) f).h

/-- The strict pairing preserves the interpretation of the coefficient cylinder
over the original bounded refinement index in the lifted chart. -/
private theorem literalStrictCoefficientPath_chart {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    (literalStrictCoefficientPath J (X := X) f).h =
      (liftedCylinderIso (BoundedMappingIndex J X)).inv ≫
        UL.map (coefficientCylinderInProduct J (X := X) f) ≫ pairedStrictSource J hX := by
  change (liftedCylinderIso (BoundedMappingIndex J X)).inv ≫ UL.map
      (boundedCompletedHomPath C J X (completedCoefficientPath C J X
        (constantCoefficientDiagram C f))).h ≫ oppositeStrictPairing C =
    (liftedCylinderIso (BoundedMappingIndex J X)).inv ≫
      UL.map (coefficientCylinderInProduct J (X := X) f) ≫ pairedStrictSource J hX
  rw [← boundedCompletedHomPair_coefficientCylinder J hX f, Functor.map_comp, pairedStrictSource,
    Category.assoc]

private theorem literalStrictCoefficientPath_original {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    (fixedCompletedHomEndpointIso C J X (HoyoisLocalizedComparison.constantCoefficient Y.obj)).hom ≫
        natTransHom (liftMappingHomotopy (boundedOriginalCoefficient C J X
          (constantCoefficientDiagram C f))) =
      natTransHom (literalStrictCoefficientPath J (X := X) f) ≫
        (fixedCompletedHomEndpointIso C J X (HoyoisLocalizedComparison.constantCoefficient Z.obj)).hom :=
  completedCoefficientEndpointNaturality C J X (constantCoefficientDiagram C f)

end

end HigherToposTheory.HoyoisTestSpaceNaturality
