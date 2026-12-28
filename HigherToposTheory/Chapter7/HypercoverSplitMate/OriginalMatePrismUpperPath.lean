module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMatePrismPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismFaces
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismPrewhiskerReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismBoundaryPathReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismOriginalWhiskers

/-! Read the two mate-augmentation homotopies in the same refined
target, evaluated at the original anchor leg image. -/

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
  (W : OriginalLocalizationPrismCharts P r)
  (p : (originalPrismSourceApex (J := J) (X := X) K).obj _⦋0⦌)

private theorem spacesHom_id_app_point (x : spaces.{u} _⦋0⦌) (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    (spacesHom (Edge.id x)).hom.app (op ⦋0⦌) p = p := by
  rw [spacesHom_id]
  rfl

set_option maxHeartbeats 220000 in
private theorem originalMateSquare_upper :
    (originalMateSquare P r W p 0).g.edge =
      (SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage a).mateAugmentation) p).edge := by
  have hs := (nativePrismSquareAt_sides (nativePrism (originalMatePrism P r)) 0
    (X := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K))
    (Z := spaces.vertexEquiv (originalPrismLocalVertex M dM K a))
    W.mateSource W.mateTarget p).2.1
  have he := nativePrismSideAt_pre_readback (originalMatePrism P r) 0
    (Edge.id (originalComparisonSource (J := J) (X := X) K)) (P.stage a).mateAugmentation
    (localizationPrism_whiskerMateSource M dM K P.T P.mate_eq r) (originalMatePrism_upper P r)
    p W.mateSource W.mateTarget
  refine hs.trans (he.trans ?_)
  exact congrArg
    (fun v => (SliceClassification.homEdge
      (specifiedTriangleHomotopy (P.stage a).mateAugmentation) v).edge)
    (spacesHom_id_app_point _ p)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
