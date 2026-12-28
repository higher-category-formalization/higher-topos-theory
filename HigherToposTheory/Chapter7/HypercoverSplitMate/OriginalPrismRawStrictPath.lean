module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathCoordinates
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! The same strict simplex before and after the coefficient endpoint cast. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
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
  (a : Index (ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌)
  (e : PrismStrictStageEdge M dM K a v g)

private abbrev originalPrismRawStrictPath :=
  ((edgeULiftUp.{u + 1} e).map (rawLocalStage M dM K a)).ofEq rfl
    (prismStrictPath_target M dM K a g)

private theorem originalPrismRawStrictPath_simplex :
    (originalPrismRawStrictPath a v g e).edge =
      (prismNativeStrictPath M dM K a v g e).edge :=
  (Edge.ofEq_edge ((edgeULiftUp.{u + 1} e).map (rawLocalStage M dM K a)) rfl
    (prismStrictPath_target M dM K a g)).trans (prismNativeStrictPath_edge M dM K a v g e).symm

end

end HigherToposTheory.HoyoisEquivalenceRecognition
