module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawPathReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawSourceRefinementTransport
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit

/-! The marked points in the canonical completed cone are the raw
marked points after the original source legs. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 165000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : a.obj.left ⟶ constantCoefficient K.obj)

private abbrev Y := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj

private def markedRawApexPoint (j : MarkedSource a) : (Y (J := J) (X := X) K) _⦋0⦌ :=
  (originalRawSourceLeg K j.obj.left).app (op ⦋0⦌) (rawPoint K (j.obj.hom.hom.left ≫ v))

private theorem sourceApexPoint_eq_raw (b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (p : b.obj.left ⟶ constantCoefficient K.obj) :
    sourceApexPoint K b p = (originalRawSourceLeg K b).app (op ⦋0⦌) (rawPoint K p) := by
  change _ = ((rawToStage (largeStrictDiagram_stage K b) ≫ (spacesHom (originalComponentLeg K b)).hom).app
    (op ⦋0⦌)) (rawPoint K p)
  change _ = (spacesHom (originalComponentLeg K b)).hom.app (op ⦋0⦌)
    ((rawToStage (largeStrictDiagram_stage K b)).app (op ⦋0⦌) (rawPoint K p))
  rw [rawPoint_in_stage]

private def markedRawRefinement {j k : MarkedSource a} (f : j ⟶ k) :=
  SliceClassification.homEdge (originalRawSourceRefinementHomotopy K f.hom.left)
    (rawPoint K (k.obj.hom.hom.left ≫ v))

private theorem markedRawApexPoint_refine {j k : MarkedSource a} (f : j ⟶ k) :
    markedRawApexPoint K v j =
      (((SSet.uliftFunctor.{u+1,u}).map
        (simplicialPresheafMappingPrecomp (constantCoefficient K.obj) f.hom.left.hom.left) ≫
        originalRawSourceLeg K j.obj.left).app (op ⦋0⦌)) (rawPoint K (k.obj.hom.hom.left ≫ v)) := by
  change _ = (originalRawSourceLeg K j.obj.left).app (op ⦋0⦌)
    (rawPoint K (f.hom.left.hom.left ≫ (k.obj.hom.hom.left ≫ v)))
  have h := congrArg (fun m : j.obj.left ⟶ a => m.hom.left) (Over.w f.hom)
  change f.hom.left.hom.left ≫ k.obj.hom.hom.left = j.obj.hom.hom.left at h
  exact congrArg (fun z : j.obj.left.obj.left ⟶ constantCoefficient K.obj =>
    (originalRawSourceLeg K j.obj.left).app (op ⦋0⦌) (rawPoint K z))
    ((congrArg (· ≫ v) h.symm).trans (Category.assoc _ _ _))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
