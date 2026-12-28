module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismRawRefinedLoop
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismRawStrictPath

/-! The augmentation loop on the literal raw stage and strict point. -/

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

private abbrev OriginalPrismRawLoopAt (a : Index (ObjectClass.split J X))
    (F : OriginalPrismRawComparison (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a)
    (v : a.obj.left ⟶ constantCoefficient K.obj)
    (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌) (e : PrismStrictStageEdge M dM K a v g)
    {z : (originalPrismSourceApex (J := J) (X := X) K).obj _⦋0⦌}
    (t : Edge (prismGlobalPoint M dM K g) ((spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom.app (op ⦋0⦌) z))
    (q : Edge ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (originalComparisonStagePoint K a v)) z) :=
  letI := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
  PrismAugmentationLoop (spacesHom (originalStageAugmentation M dM K a)).hom
    t (q.map (spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom)
    (homMk (prismRawComparisonAt (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a v F) ≫ homMk (originalPrismRawStrictPath a v g e))

end

end HigherToposTheory.HoyoisEquivalenceRecognition
