module
public import HigherToposTheory.Chapter7.HypercoverIndex
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
public import HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit
import all HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit

/-! The canonical cone homotopy acts on the whole original raw mapping complex. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u})

private abbrev L := SSet.uliftFunctor.{u + 1, u}

/-- The raw simplicial presheaf mapping complex maps to the actual global
source by the Ex∞ chart and its original radial leg. -/
public def originalRawSourceLeg (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) :
    (SSet.uliftFunctor.{u + 1, u}).obj
      (simplicialPresheafMappingSpace a.obj.left ((Functor.const Cᵒᵖ).obj K.obj)) ⟶
    (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj :=
  rawToStage (largeStrictDiagram_stage K a) ≫ (spacesHom (originalComponentLeg K a)).hom

private theorem rawSourceRefinementHomotopy_target {a b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : a ⟶ b) :
    rawToStage (largeStrictDiagram_stage K b) ≫
      ((spacesHom (sourceStageRefinement K r)).hom ≫ (spacesHom (originalComponentLeg K a)).hom) =
    L.map (simplicialPresheafMappingPrecomp (constantCoefficient K.obj) r.hom.left) ≫ originalRawSourceLeg K a := by
  change _ = L.map (simplicialPresheafMappingPrecomp (constantCoefficient K.obj) r.hom.left) ≫
    (rawToStage (largeStrictDiagram_stage K a) ≫ (spacesHom (originalComponentLeg K a)).hom)
  rw [← Category.assoc, originalStageRefinement_raw, Category.assoc]

/-- Evaluate the same actual cone triangle on the raw mapping complex,
with the endpoints expressed by the literal refinement and colimit legs. -/
public def originalRawSourceRefinementHomotopy {a b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : a ⟶ b) :
    SSet.Homotopy (originalRawSourceLeg K b)
      ((SSet.uliftFunctor.{u + 1, u}).map
        (simplicialPresheafMappingPrecomp ((Functor.const Cᵒᵖ).obj K.obj) r.hom.left) ≫
        originalRawSourceLeg K a) :=
  let H := SliceClassification.homotopyPrecomp (rawToStage (largeStrictDiagram_stage K b))
    (sourceRefinementHomotopy K r)
  { h := H.h
    h₀ := H.h₀
    h₁ := H.h₁.trans (rawSourceRefinementHomotopy_target K r)
    rel := H.rel }

end
end HigherToposTheory.HoyoisEquivalenceRecognition
