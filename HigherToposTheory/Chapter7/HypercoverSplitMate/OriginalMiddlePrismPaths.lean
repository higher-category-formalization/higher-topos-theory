module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismFaces
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismPrewhiskerReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismPostwhiskerReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths

/-! Read the three non-diagonal moving sides of the original middle
prism at its literal source point. -/

open CategoryTheory Opposite SSet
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

private abbrev originalMiddleSquare (k : Fin 3) :=
  nativePrismSquareAt (nativeOriginalMiddlePrism P r) k W.middleSource W.middleTarget p

private theorem originalMiddleSquare_lower :
    (originalMiddleSquare P r W p 2).k.edge =
      ((SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage b).unitDiagonal) p).map
        (spacesHom (targetRefinement M dM K r)).hom).edge := by
  have hs := nativePrismSquareAt_sides (nativeOriginalMiddlePrism P r) 2 W.middleSource W.middleTarget p
  exact hs.2.2.2.trans (nativePrismSideAt_post_readback (originalMiddlePrism P r) 2
    (P.stage b).unitDiagonal (targetRefinement M dM K r)
    (originalMiddlePrism_lower P r) (originalMiddlePrism_targetRefinement P r)
    p W.middleSource W.middleTarget)


end

end HigherToposTheory.HoyoisEquivalenceRecognition
