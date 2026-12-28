module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismLocalClassReceiver
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismReversePaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismHomotopyNaturality
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismPathCancellation
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverSplitMateRawStage
import HigherToposTheory.Chapter6.AdjunctionCounits

/-! Apply the two actual prism class equations to the native mate homotopy. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}
  {m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)}
  (P : SplitMatePrismData M dM K m) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)
  (W : OriginalLocalizationPrismCharts P r) (p : (originalPrismSourceStage K b).obj _⦋0⦌)

set_option maxHeartbeats 1000000 in
private theorem originalPrismForward_naturality_of_classes
    (middle : OriginalPrismMiddleEquation P r W p)
    (mate : OriginalPrismMateEquation P r W p) :
    OriginalPrismForwardNaturality P r W p := by
  let Y := (originalPrismLocalKan (M := M) (dM := dM) (K := K) a).obj
  let hY : Y.KanComplex := (originalPrismLocalKan (M := M) (dM := dM) (K := K) a).property
  let hG := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  let q := prismSourceMove (K := K) r p
  let A := (spacesHom (originalStageAugmentation M dM K a)).hom
  rw [OriginalPrismForwardNaturality, ← originalPrismAugmentedMove_map (m := m) r p]
  refine @localizationPrism_forwardClass Y.HomotopyCategory _ hG _ _ _ _ _ _ _
    (homMk (prismMiddlePath₀ P r p)) (homMk (prismMiddlePath₁ P r W p))
    (homMk (originalPrismDiagonal₀ P r W p)) (homMk (originalPrismDiagonal₁ P r W p))
    (homMk (prismMatePath₀ P r p)) (homMk (prismMatePath₁ P (a := a) p))
    (homMk (prismMatePathAtRefinedPoint P r p))
    (homMk (prismDiagonalMove P r p)) (homMk (q.map ((spacesHom m).hom ≫ A))) ?_ ?_ ?_
  · exact middle
  · exact mate
  · simpa only [q, A, prismDiagonalMove, prismMatePathAtRefinedPoint, prismMatePath₁] using
      originalPrismMateHomotopy_naturality P r p

private theorem originalPrismReverse_naturality_of_classes
    (H₀ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b)
    (H₁ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a)
    (i₀ : OriginalPrismStageInverseClass (P.stage b).mateAugmentation (P.stage b).unitDiagonal H₀)
    (i₁ : OriginalPrismStageInverseClass (P.stage a).mateAugmentation (P.stage a).unitDiagonal H₁)
    (middle : OriginalPrismMiddleEquation P r W p)
    (mate : OriginalPrismMateEquation P r W p) :
    prismAugmentedMove (m := m) r p ≫ homMk (prismReverseUpper P r W p H₁) =
      homMk (prismReverseLower r p H₀) :=
  originalPrismReverse_naturality_of_forward P r W p H₀ H₁ i₀ i₁
    (originalPrismForward_naturality_of_classes P r W p middle mate)


end

end HigherToposTheory.HoyoisEquivalenceRecognition
