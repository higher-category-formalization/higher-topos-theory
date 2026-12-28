module

import all HigherToposTheory.Chapter7.ClassicalEtaleConstantChartEndpoint
import all HigherToposTheory.Chapter7.ClassicalEtaleConstantChart
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients

/-! The original bounded mapping family with its strict completed coefficient chart. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification CartesianMonoidalCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private abbrev stageProjection := fst (BoundedMappingIndex J X) spaces.{u}
private abbrev testProjection := snd (BoundedMappingIndex J X) spaces.{u}
private abbrev coefficientToChart := testProjection J (X := X) ≫ raisedConstantTest C hX

private abbrev chartSource :=
  smallMappingDiagram (locallySmallPresheaves C) (projection J X)
    (testProjection J (X := X) ≫ completedConstantTest hX)

private def chartSourceCylinder :=
  smallMappingDiagram (locallySmallPresheaves C) (fst (testIndex J X) _ ≫ projection J X)
    (testProjection J (X := X) ▷ _ ≫ (completedConstantTestUnit hX).h)

private def chartSourceChange : SSet.Homotopy (smallIntrinsicSource J X) (chartSource J hX) :=
  simplicialHomotopyOfCylinder (chartSourceCylinder J hX)
    (by
      rw [chartSourceCylinder, smallMappingDiagram_pre, SSet.ι₀_comp_assoc,
        (completedConstantTestUnit hX).h₀]
      rfl)
    (by
      rw [chartSourceCylinder, smallMappingDiagram_pre, SSet.ι₁_comp_assoc,
        (completedConstantTestUnit hX).h₁]
      unfold chartSource
      simp [SSet.ι₁])

private theorem chartSourceChange_isIso (k : (testIndex J X) _⦋0⦌) :
    IsIso (homMk (homEdge (chartSourceChange J hX) k)) := by
  let q := smallMappingDiagram (locallySmallPresheaves C)
    (SSet.const ((projection J X).app (op ⦋0⦌) k)) (𝟙 (presheaves (nerve C)))
  let t := (testProjection J (X := X)).app (op ⦋0⦌) k
  let e := homEdge (completedConstantTestUnit hX) t
  have I : IsIso (homMk e) := completedConstantTestUnit_isIso hX t
  have hI : IsIso (homMk (e.map q)) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ I
  refine isIso_homMk_of_edge_eq _ _ ?_ hI
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm e.edge ≫ q =
    lift (SSet.const k) (𝟙 _) ≫ chartSourceCylinder J hX
  rw [chartSourceCylinder, smallMappingDiagram_pre, smallMappingDiagram_pre]
  congr 1
  · rw [← Category.assoc, lift_fst, SSet.const_comp]
    rfl
  · rw [Category.comp_id, ← Category.assoc, lift_whiskerRight, SSet.const_comp, homEdge_yoneda]

private abbrev pairedStrictSource :=
  UL.map (boundedCompletedHomPair C J X (stageProjection J (X := X)) (coefficientToChart J hX)) ≫
    oppositeStrictPairing C

private def pairedCompletedComparison :
    SSet.Homotopy (pairedStrictSource J hX) (UL.map (chartSource J hX) ≫ spacesValueUniverseLift.{u}) := by
  let H := boundedCompletedHomComparison C J X (stageProjection J (X := X)) (coefficientToChart J hX)
  have h : coefficientToChart J hX ≫ raisedCompletedPresheafHomChart C =
      testProjection J (X := X) ≫ completedConstantTest hX := by
    rw [coefficientToChart, Category.assoc, raisedConstantTest_chart]
  exact simplicialHomotopyOfCylinder H.h H.h₀ (H.h₁.trans (by rw [h]))

end

end HigherToposTheory.HoyoisTestSpaceNaturality
