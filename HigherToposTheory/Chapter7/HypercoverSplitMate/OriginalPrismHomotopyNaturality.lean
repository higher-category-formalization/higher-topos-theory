module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismLocalClassReceiver
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverSplitMateRawStage
import HigherToposTheory.Chapter6.AdjunctionCounits

/-! The actual mate-augmentation homotopy on the moving source path. -/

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
  (p : (originalPrismSourceStage K b).obj _⦋0⦌)

private abbrev prismMatePathAtRefinedPoint :=
  SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage a).mateAugmentation)
    (((spacesHom (sourceStageRefinement K r)).hom ≫ (spacesHom (originalComponentLeg K a)).hom).app (op ⦋0⦌) p)

private abbrev prismDiagonalMove :=
  (prismSourceMove (K := K) r p).map (spacesHom (P.stage a).diagonal).hom

private abbrev originalPrismMateHomotopy_naturality :=
  SliceClassification.homEdge_naturality
    (K := (originalPrismSourceApex (J := J) (X := X) K).obj)
    (Y := (originalPrismLocalKan (M := M) (dM := dM) (K := K) a).obj)
    (specifiedTriangleHomotopy (P.stage a).mateAugmentation) (prismSourceMove (K := K) r p)

private theorem originalPrismAugmentedMove_map :
    homMk ((prismSourceMove (K := K) r p).map
      ((spacesHom m).hom ≫ (spacesHom (originalStageAugmentation M dM K a)).hom)) =
      prismAugmentedMove (m := m) r p :=
  congrArg homMk (Edge.ext rfl)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
