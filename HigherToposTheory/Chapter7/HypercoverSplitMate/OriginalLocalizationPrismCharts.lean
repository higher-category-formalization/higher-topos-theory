module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismFaces
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismEndpointCoordinates

/-! Identify the common endpoint objects of the two original prisms
with the original source stage, source apex, and refined target. -/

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

private abbrev originalPrismSourceStage (K : KanCat.{u}) (b : Index (ObjectClass.split J X)) : KanCat.{u + 1} :=
  spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage b))

private abbrev originalPrismSourceApex (K : KanCat.{u}) : KanCat.{u + 1} :=
  spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)

private abbrev originalPrismLocalKan (a : Index (ObjectClass.split J X)) : KanCat.{u + 1} :=
  spaces.vertexEquiv (originalPrismLocalVertex M dM K a)

private abbrev nativeOriginalMiddlePrism := nativePrism (originalMiddlePrism P r)
private abbrev nativeOriginalMatePrism := nativePrism (originalMatePrism P r)

private structure OriginalLocalizationPrismCharts where
  middleSource : nativeTetVertex (prismTetraBoundary (nativeOriginalMiddlePrism P r) 2) 0 =
    originalPrismSourceStage K b
  middleTarget : nativeTetVertex (prismTetraBoundary (nativeOriginalMiddlePrism P r) 2) 3 =
    originalPrismLocalKan (M := M) (dM := dM) (K := K) a
  mateSource : nativeTetVertex (prismTetraBoundary (nativeOriginalMatePrism P r) 2) 0 =
    originalPrismSourceApex (J := J) (X := X) K
  mateTarget : nativeTetVertex (prismTetraBoundary (nativeOriginalMatePrism P r) 2) 3 =
    originalPrismLocalKan (M := M) (dM := dM) (K := K) a

private theorem exists_originalLocalizationPrismCharts
    (p : (originalPrismSourceStage K b).obj _⦋0⦌) : Nonempty (OriginalLocalizationPrismCharts P r) := by
  let ρ := targetRefinement M dM K r
  obtain ⟨hm₀, hm₁⟩ := exists_nativePrismEndpointCoordinates (originalMiddlePrism P r)
    (P.stage b).unitDiagonal ρ (originalMiddlePrism_lower P r) (originalMiddlePrism_targetRefinement P r) p
  obtain ⟨ha₀, ha₁⟩ := exists_nativePrismEndpointCoordinates (originalMatePrism P r)
    (P.stage b).mateAugmentation ρ (originalMatePrism_lower P r) (originalMatePrism_targetRefinement P r)
    ((spacesHom (originalComponentLeg K b)).hom.app (op ⦋0⦌) p)
  exact ⟨⟨hm₀, hm₁, ha₀, ha₁⟩⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
