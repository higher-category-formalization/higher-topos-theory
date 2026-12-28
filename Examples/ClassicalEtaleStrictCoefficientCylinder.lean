module

import all HigherToposTheory.Chapter7.ClassicalEtaleStrictCoefficientCylinder
import HigherToposTheory.Chapter7.ClassicalEtaleCoefficientCylinder
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedSourceFamily
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointNaturality
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all Examples.ClassicalEtalePostnikovNaturality
import HigherToposTheory.Chapter1.DiscreteSpaces

/-! The original strict endpoint square on the moving Boolean coefficient. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisLocalizedComparison HoyoisTestSpaceNaturality SliceClassification

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- At the terminal chart over Spec ℤ the coefficient map sends false to true, and
its lifted strict action commutes with the two original endpoint comparisons. -/
private theorem movingStrictCoefficientSquare :
    let C := Site movingBase
    let J := topology movingBase
    let X := ⊤_ C
    let P := constantCoefficient (C := C) (discreteKan Bool).obj
    let f := constantCoefficientDiagram C boolFlip
    (f.app (op X)).app (op ⦋0⦌) false = true ∧
    strictCoefficientCylinder J (X := X) boolFlip =
        (liftedCylinderIso (BoundedMappingIndex J X)).inv ≫
          (SSet.uliftFunctor.{2, 1}).map (coefficientCylinderInProduct J (X := X) boolFlip) ≫
          pairedStrictSource J (terminalIsTerminal (C := C)) ∧
    (fixedCompletedHomEndpointIso C J X P).hom ≫
        natTransHom (liftMappingHomotopy (boundedOriginalCoefficient C J X f)) =
      natTransHom (literalStrictCoefficientPath J (X := X) boolFlip) ≫
        (fixedCompletedHomEndpointIso C J X P).hom :=
  ⟨rfl, literalStrictCoefficientPath_chart _ _ boolFlip,
    literalStrictCoefficientPath_original _ boolFlip⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
