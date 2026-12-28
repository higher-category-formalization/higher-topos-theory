module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismRawAugmentationLoop
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismRawRefinedLoop
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismMarkedEquation
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathRestriction
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismUniformAugmentationLoop
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismMarkedClassCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismAugmentationLoopCoordinates
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! The prism transfers the raw anchor loop to the original strict refinement. -/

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
  {hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}}
  {hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J}
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}

private abbrev m := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K

variable (P : SplitMatePrismData M dM K (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)
  (W : OriginalLocalizationPrismCharts P r)
  (v : b.obj.left ⟶ constantCoefficient K.obj) (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌)

include W in
set_option maxHeartbeats 700000 in
private theorem originalPrism_refinedRawAugmentationLoop
    (F₀ : OriginalPrismRawComparison (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) b)
    (F₁ : OriginalPrismRawComparison (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a)
    (e₀ : PrismStrictStageEdge M dM K b v g) (e₁ : PrismStrictStageEdge M dM K a (r.hom.left ≫ v) g)
    (s₀ : PrismRawStrictStagePath g b v) (s₁ : PrismRawStrictStagePath g a (r.hom.left ≫ v))
    (he₀ : s₀.edge = (prismNativeStrictPath M dM K b v g e₀).edge)
    (he₁ : s₁.edge = (prismNativeStrictPath M dM K a (r.hom.left ≫ v) g e₁).edge)
    (i₀ : OriginalPrismStageInverseClass (P.stage b).mateAugmentation (P.stage b).unitDiagonal F₀.completed)
    (i₁ : OriginalPrismStageInverseClass (P.stage a).mateAugmentation (P.stage a).unitDiagonal F₁.completed)
    (he : PrismStrictMarkRestriction r v g e₀ e₁)
    {z : (originalPrismSourceApex (J := J) (X := X) K).obj _⦋0⦌}
    (t : Edge (prismGlobalPoint M dM K g) ((spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom.app (op ⦋0⦌) z))
    (q₀ : Edge (originalPrismAnchorSourceImage (K := K) (b := b) (originalComparisonStagePoint K b v)) z)
    (q₁ : Edge ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (prismMarkedRefinedPoint (K := K) r v)) z)
    (hq : homMk (originalSourceRefinementPath K r v) ≫ homMk q₁ = homMk q₀)
    (h₀ : letI := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
      PrismAugmentationLoop (spacesHom (originalStageAugmentation M dM K b)).hom t (q₀.map (spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom)
        (homMk (prismRawComparisonAt (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) b v F₀) ≫ homMk s₀)) :
    letI := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
    PrismAugmentationLoop (spacesHom (originalStageAugmentation M dM K a)).hom t (q₁.map (spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom)
      (homMk (prismRawComparisonAt (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a (r.hom.left ≫ v) F₁) ≫ homMk s₁) := by
  have hd := originalPrismMarked_localEquation (m := m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw)) P r W v g F₀.completed F₁.completed i₀ i₁ e₀ e₁ he
  exact originalPrism_refinedRawAugmentationLoop_of_localClass (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) r v g F₀ F₁ e₀ e₁ s₀ s₁
    he₀ he₁ hd t q₀ q₁ hq h₀

end

end HigherToposTheory.HoyoisEquivalenceRecognition
