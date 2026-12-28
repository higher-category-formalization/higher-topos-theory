module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismRawLoopAt
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismSourcePathReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathRestriction
import all HigherToposTheory.Chapter7.HypercoverSplitMate.MarkedTargetPaths

/-! Transfer of the actual marked augmentation loop under strict refinement. -/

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

private abbrev OriginalPrismMarkedLoopRefinement : Prop :=
    ∀ {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (v : b.obj.left ⟶ constantCoefficient K.obj)
        (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌)
        (e₀ : PrismStrictStageEdge M dM K b v g) (e₁ : PrismStrictStageEdge M dM K a (r.hom.left ≫ v) g)
        (_ : PrismStrictMarkRestriction r v g e₀ e₁)
        {z : (originalPrismSourceApex (J := J) (X := X) K).obj _⦋0⦌}
        (t : Edge (prismGlobalPoint M dM K g) ((spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom.app (op ⦋0⦌) z))
        (q₀ : Edge ((spacesHom (originalComponentLeg K b)).hom.app (op ⦋0⦌) (originalComparisonStagePoint K b v)) z)
        (q₁ : Edge ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (prismMarkedRefinedPoint (K := K) r v)) z),
        homMk (originalSourceRefinementPath K r v) ≫ homMk q₁ = homMk q₀ →
        OriginalPrismRawLoopAt (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) b (markedStageComparison M hMcof hMw dM K b) v g e₀ t q₀ →
        OriginalPrismRawLoopAt (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a (markedStageComparison M hMcof hMw dM K a) (r.hom.left ≫ v) g e₁ t q₁

end

end HigherToposTheory.HoyoisEquivalenceRecognition
