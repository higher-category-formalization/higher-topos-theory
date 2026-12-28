module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientBaseComparison
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedCoefficientSquare

/-! The original constant coefficient action on the literal source family,
before taking components. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison SliceClassification

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

set_option maxHeartbeats 900000 in
private theorem literalBoundedMappingFamily_edge {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    natTransHom (homotopyPostcomp (literalBoundedMappingFamily J hX) (strictTestPath J (X := X) f)) ≫
        eqToHom (congrArg functorHomotopyObj (literalBoundedMappingFamily_fixed J hX Z)) =
      eqToHom (congrArg functorHomotopyObj (literalBoundedMappingFamily_fixed J hX Y)) ≫
        natTransHom (liftMappingHomotopy (boundedOriginalCoefficient C J X (constantCoefficientDiagram C f))) := by
  let L := pairedKanEndpointComparison J hX
  let E := strictTestPath J (X := X) f
  let s (W : KanCat.{u}) := strictSlice J (X := X) W
  let A (W : KanCat.{u}) := natTransHom (homotopyPrecomp (s W) L)
  let a (W : KanCat.{u}) := eqToHom (congrArg functorHomotopyObj (pairedStrictSource_slice J hX W))
  let b (W : KanCat.{u}) := eqToHom (congrArg functorHomotopyObj (literalBoundedMappingFamily_fixed J hX W))
  let B (W : KanCat.{u}) :=
    (fixedCompletedHomEndpointIso C J X (constantCoefficient W.obj)).hom
  let S := natTransHom (homotopyPostcomp (pairedStrictSource J hX) E)
  let N := natTransHom (homotopyPostcomp (literalBoundedMappingFamily J hX) E)
  let F := natTransHom (literalStrictCoefficientPath J (X := X) f)
  let O := natTransHom (liftMappingHomotopy (boundedOriginalCoefficient C J X (constantCoefficientDiagram C f)))
  have h (W : KanCat.{u}) : A W ≫ b W = a W ≫ B W :=
    natTransHom_transport (pairedStrictSource_slice J hX W) (literalBoundedMappingFamily_fixed J hX W)
      (homotopyPrecomp (s W) L) (fixedCompletedHomEndpointComparison C J X (constantCoefficient W.obj))
      (pairedKanEndpointComparison_fixed_h J hX W)
  have hs : S ≫ a Z = a Y ≫ F :=
    natTransHom_transport (pairedStrictSource_slice J hX Y) (pairedStrictSource_slice J hX Z)
      (homotopyPostcomp (pairedStrictSource J hX) E) (literalStrictCoefficientPath J (X := X) f)
      (strictTestPath_comp_strict J hX f)
  have hn : S ≫ A Z = A Y ≫ N := natTransHom_interchange L E
  have ho : B Y ≫ O = F ≫ B Z := literalStrictCoefficientPath_original J (X := X) f
  have hAb : IsIso (A Y ≫ b Y) := by rw [h]; infer_instance
  have : IsIso (b Y) := inferInstanceAs (IsIso (eqToHom _))
  have : IsIso (A Y) := (isIso_comp_right_iff (A Y) (b Y)).1 hAb
  change N ≫ b Z = b Y ≫ O
  apply (cancel_epi (A Y)).1
  calc
    A Y ≫ N ≫ b Z = (S ≫ A Z) ≫ b Z := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b Z) hn.symm)
    _ = S ≫ a Z ≫ B Z := by rw [Category.assoc, h]
    _ = a Y ≫ F ≫ B Z := by simpa only [Category.assoc] using congrArg (· ≫ B Z) hs
    _ = a Y ≫ B Y ≫ O := by rw [← ho]
    _ = A Y ≫ b Y ≫ O := by simpa only [Category.assoc] using congrArg (· ≫ O) (h Y).symm

end

end HigherToposTheory.HoyoisTestSpaceNaturality
