module

import all HigherToposTheory.Chapter7.ClassicalEtaleProductCoefficientNaturality
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovCoefficient
import all HigherToposTheory.Chapter6.HomotopyCategoryEvaluation

/-! Read the original evaluated coefficient on the whole cone before taking components. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (fst snd)
open BraidedCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification HoyoisEquivalenceRecognition
open SmallEtaleLimitSite.ClassicalEtaleRestriction

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev originalEvaluationHomotopy {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  homotopyPrecomp (boundedMappingCone J X) (evaluationHomotopy (spacesEdgeOfHom f))

private theorem originalEvaluationHomotopy_base_h {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    (homotopyPrecomp (simplicialRightConeDiagram.app _) (originalEvaluationHomotopy J X f)).h =
      (evaluatedPath J (X := X) f).h := by
  let T := BoundedMappingIndex J X
  let e := SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge
  let U := spaces.{u}
  let B := boundedCorepresentables J X
  change ((simplicialRightConeDiagram.app T ▷ Δ[1]) ≫
        (boundedMappingCone J X ▷ Δ[1]) ≫ (β_ _ _).hom ≫ (e ▷ _) ≫ (ihom.ev U).app U) =
    (T ◁ e) ≫ uncurry (boundedMappingDiagram J X)
  rw [← Category.assoc (simplicialRightConeDiagram.app T ▷ _), ← comp_whiskerRight,
    boundedMappingCone_base, boundedMappingDiagram, transposeFamily, uncurry_curry]
  change (B ▷ Δ[1]) ≫ (β_ _ _).hom ≫ (e ▷ _) ≫ (ihom.ev U).app U =
    (T ◁ e) ≫ (β_ _ _).hom ≫ uncurry B
  rw [braiding_naturality_left_assoc, whisker_exchange_assoc,
    ← braiding_naturality_right_assoc, ← uncurry_id_eq_ev, ← uncurry_natural_left,
    Category.comp_id]

end

end HigherToposTheory.HoyoisTestSpaceNaturality
