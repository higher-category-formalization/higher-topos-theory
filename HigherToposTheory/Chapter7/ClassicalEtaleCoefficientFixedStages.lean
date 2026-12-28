module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientBaseComparison
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedSource
import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedConeHomotopy

/-! Restriction of the constituent whole-coefficient comparisons to the
existing fixed Kan diagrams. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison SliceClassification

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private theorem strictSlice_lift_mapping (W : KanCat.{u})
    (F : testIndex J X ⟶ spaces.{u}) :
    strictSlice J (X := X) W ≫ UL.map F ≫ spacesValueUniverseLift.{u} =
      UL.map (boundedSourceTestSlice J X W ≫ F) ≫ spacesValueUniverseLift.{u} := by
  rw [Functor.map_comp, Category.assoc]

private theorem coefficientBaseComparison_restrict_lift (W : KanCat.{u}) {p q : testIndex J X ⟶ spaces.{u}}
    (H : SSet.Homotopy p q) :
    natTransWhiskerLeft (strictSlice J (X := X) W)
      (strictSlice_lift_mapping J W p) (strictSlice_lift_mapping J W q)
      (natTransHom (liftMappingHomotopy H)) =
        natTransHom (liftMappingHomotopy (homotopyPrecomp (boundedSourceTestSlice J X W) H)) := by
  apply natTransWhiskerLeft_natTransHom
  exact (liftMappingHomotopy_pre_h (boundedSourceTestSlice J X W) H).symm

private theorem coefficientBaseComparison_restrict_KanEndpoint (W : KanCat.{u}) :
    natTransWhiskerLeft (strictSlice J (X := X) W)
      (pairedStrictSource_slice J hX W) (literalBoundedMappingFamily_fixed J hX W)
      (natTransHom (pairedKanEndpointComparison J hX)) =
        (fixedCompletedHomEndpointIso C J X (constantCoefficient W.obj)).hom := by
  change _ = natTransHom (fixedCompletedHomEndpointComparison C J X (constantCoefficient W.obj))
  exact natTransWhiskerLeft_natTransHom _ _ _ _ _
    (pairedKanEndpointComparison_fixed_h J hX W).symm

end

end HigherToposTheory.HoyoisTestSpaceNaturality
