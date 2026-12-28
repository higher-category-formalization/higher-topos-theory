module

import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedSourceFamily
import all HigherToposTheory.Chapter7.ClassicalEtaleConstantChartEndpoint
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients

/-! Fixed original coefficients in the whole completed Hom pairing. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality CartesianMonoidalCategory SliceClassification

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private abbrev strictFamilyLabels :=
  UL.map (boundedCompletedHomPair C J X (stageProjection J (X := X)) (coefficientToChart J hX))

private abbrev strictFixedLabels (Y : KanCat.{u}) :=
  UL.map (boundedCompletedHomPair C J X (𝟙 _) (SSet.const (completedCoefficientVertex C
    (HoyoisLocalizedComparison.constantCoefficient Y.obj))))

private abbrev strictSlice (Y : KanCat.{u}) :=
  UL.map (boundedSourceTestSlice J X Y)

private theorem strictFamilyLabels_slice (Y : KanCat.{u}) :
    strictSlice J (X := X) Y ≫ strictFamilyLabels J hX = strictFixedLabels J (X := X) Y := by
  let s := boundedSourceTestSlice J X Y
  have h₁ : s ≫ stageProjection J (X := X) = 𝟙 _ := lift_fst _ _
  have h₂ : s ≫ coefficientToChart J hX =
      SSet.const (completedCoefficientVertex C (HoyoisLocalizedComparison.constantCoefficient Y.obj)) := by
    rw [coefficientToChart, ← Category.assoc]
    change (lift (𝟙 _) (SSet.const (spaces.ofKan Y)) ≫ snd _ _) ≫ raisedConstantTest C hX = _
    rw [lift_snd, SSet.const_comp, raisedConstantTest_vertex]
  unfold strictSlice strictFamilyLabels strictFixedLabels
  rw [← Functor.map_comp]
  apply congrArg UL.map
  unfold boundedCompletedHomPair
  rw [comp_lift, ← Category.assoc s (coefficientToChart J hX), ← Category.assoc s (stageProjection J), h₁, h₂]

/-- The restriction to a fixed original coefficient uses the same comparison
edge at every original bounded stage. -/
private theorem pairedCompletedComparison_edge_at (i : (BoundedMappingIndex J X) _⦋0⦌)
    (Y : KanCat.{u}) :
    (homEdge (pairedCompletedComparison J hX)
        ((strictSlice J (X := X) Y).app (op ⦋0⦌) (ULift.up i))).edge =
      (homEdge (fixedCompletedPresheafHomComparison C J X
        (HoyoisLocalizedComparison.constantCoefficient Y.obj)) (ULift.up i)).edge := by
  let H := completedPresheafSmallHomComparison C
  let k : (UL.obj (BoundedMappingIndex J X)) _⦋0⦌ := ULift.up i
  let s := strictSlice J (X := X) Y
  let r := strictFamilyLabels J hX
  let r' := strictFixedLabels J (X := X) Y
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, homEdge_yoneda]
  change lift (SSet.const (s.app (op ⦋0⦌) k)) (𝟙 _) ≫ (r ▷ _) ≫ H.h =
    lift (SSet.const k) (𝟙 _) ≫ (r' ▷ _) ≫ H.h
  have hAt : r.app (op ⦋0⦌) (s.app (op ⦋0⦌) k) = r'.app (op ⦋0⦌) k :=
    congrArg (fun m : UL.obj (BoundedMappingIndex J X) ⟶ UL.obj (oppositeChartPair C) => m.app (op ⦋0⦌) k) (strictFamilyLabels_slice J hX Y)
  simp only [← Category.assoc, lift_whiskerRight, SSet.const_comp, hAt]

end

end HigherToposTheory.HoyoisTestSpaceNaturality
