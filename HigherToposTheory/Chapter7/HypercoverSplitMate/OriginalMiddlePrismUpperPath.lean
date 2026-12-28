module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismFaces
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismBoundaryPathReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismPrewhiskerReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismOriginalWhiskers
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

set_option maxHeartbeats 220000 in
private theorem originalMiddleSquare_upper :
    (originalMiddleSquare P r W p 0).g.edge =
      (SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage a).unitDiagonal)
        ((spacesHom (sourceStageRefinement K r)).hom.app (op ⦋0⦌) p)).edge := by
  have he : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ prismSimplex (0 : Fin 3) ≫
      originalMiddlePrism P r = SSet.yonedaEquiv.symm (sourceStageRefinement K r).edge :=
    (localizationPrism_whiskerSource K P.T P.unit_eq r).2
  have hside := nativePrismSideAt_pre_readback (originalMiddlePrism P r) 0
    (sourceStageRefinement K r) (P.stage a).unitDiagonal he (originalMiddlePrism_upper P r)
    p W.middleSource W.middleTarget
  have hs := (nativePrismSquareAt_sides (nativePrism (originalMiddlePrism P r)) 0
    (X := spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage b)))
    (Z := spaces.vertexEquiv (originalPrismLocalVertex M dM K a))
    W.middleSource W.middleTarget p).2.1
  exact hs.trans hside



end

end HigherToposTheory.HoyoisEquivalenceRecognition
