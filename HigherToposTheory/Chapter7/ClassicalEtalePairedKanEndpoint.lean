module

import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedKanLabelFixed
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport

/-! The coherent endpoint change from the completed chart to the literal source. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison SliceClassification

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private abbrev pairedKanLabels :=
  completedKanLabelOn C J X (stageProjection J (X := X)) (coefficientToChart J hX)

/-- The whole space-valued source family, with the original universe lift. -/
private def literalBoundedMappingFamily :=
  pairedKanLabels J hX ≫ completedLiftedValue.{u}

/-- On the original fixed coefficient slice the family is literally the
existing bounded mapping-spaces diagram. -/
private theorem literalBoundedMappingFamily_fixed (Y : KanCat.{u}) :
    strictSlice J (X := X) Y ≫ literalBoundedMappingFamily J hX =
      UL.map (boundedInclusionOp J X ≫ mappingSpaces (constantCoefficient Y.obj)) ≫
        spacesValueUniverseLift.{u} := by
  unfold literalBoundedMappingFamily pairedKanLabels
  rw [← Category.assoc, pairedKanLabel_fixed C J X hX Y, fixedCompletedKanLabel_lifted]

/-- One endpoint comparison over all bounded stages and all coefficients. -/
private def pairedKanEndpointComparison :
    SSet.Homotopy (pairedStrictSource J hX) (literalBoundedMappingFamily J hX) :=
  let H := homotopyPrecomp (pairedKanLabels J hX) completedRawValueComparison.{u}
  simplicialHomotopyOfCylinder H.h
    (H.h₀.trans (completedKanLabelOn_raw C J X (stageProjection J (X := X)) (coefficientToChart J hX)))
    H.h₁

private theorem pairedKanEndpointComparison_fixed_h (Y : KanCat.{u}) :
    (homotopyPrecomp (strictSlice J (X := X) Y) (pairedKanEndpointComparison J hX)).h =
      (fixedCompletedHomEndpointComparison C J X (constantCoefficient Y.obj)).h := by
  change (UL.map (boundedSourceTestSlice J X Y) ▷ (Δ[1] : SSet.{u + 2})) ≫
      (pairedKanLabels J hX ▷ _) ≫ completedRawValueComparison.{u}.h =
    (fixedCompletedKanLabel C J X (constantCoefficient Y.obj) ▷ _) ≫ completedRawValueComparison.{u}.h
  rw [← Category.assoc, ← comp_whiskerRight, pairedKanLabel_fixed C J X hX Y]

set_option maxHeartbeats 550000 in
private theorem pairedKanEndpointComparison_isIso :
    IsIso (natTransHom (pairedKanEndpointComparison J hX)) := by
  have hi : IsIso (natTransHom completedRawValueComparison.{u}) := by
    rw [completedRawValueComparison_class]
    infer_instance
  apply (natTransHom_isIso_iff _).2
  intro i
  refine isIso_homMk_of_edge_eq
    (homEdge completedRawValueComparison.{u} ((pairedKanLabels J hX).app (op ⦋0⦌) i))
    (homEdge (pairedKanEndpointComparison J hX) i) ?_ ((natTransHom_isIso_iff _).1 hi _)
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, homEdge_yoneda]
  change lift (SSet.const ((pairedKanLabels J hX).app (op ⦋0⦌) i)) (𝟙 _) ≫
      completedRawValueComparison.{u}.h =
    lift (SSet.const i) (𝟙 _) ≫ (pairedKanLabels J hX ▷ _) ≫ completedRawValueComparison.{u}.h
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]

end

end HigherToposTheory.HoyoisTestSpaceNaturality
