module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.CodedRectifiedSourceTrace
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter7.BoundedHypercoverColimit

/-! The chosen rectification and all strict marks share one source apex
and the original based path from the starting hypercover. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverInitiality HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op}

structure OriginalRectifiedRefinementPaths (K : KanCat.{u}) (R : BoundedKanEvaluation i K)
    (b : BoundedSplitHypercover.Index J X)
    (v : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b).obj.left ⟶ constantCoefficient K.obj)
    {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    (t : Edge (sourceApexPoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) v) z) where
  trace : CodedRectifiedSourceTrace K R b v t
  path {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : a ⟶ HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) :
    Edge (sourceApexPoint K a (r.hom.left ≫ v)) z
  path_class {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : a ⟶ HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) :
    homMk (originalSourceRefinementPath K r v) ≫ homMk (path r) = homMk t

theorem exists_originalRectifiedRefinementPaths (K : KanCat.{u}) (R : BoundedKanEvaluation i K)
    (hi : IsCofinal i) (b : BoundedSplitHypercover.Index J X)
    (v : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b).obj.left ⟶ constantCoefficient K.obj)
    {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    (t : Edge (sourceApexPoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) v) z) :
    Nonempty (OriginalRectifiedRefinementPaths K R b v t) := by
  obtain ⟨trace⟩ := exists_codedRectifiedSourceTrace K R hi b v t
  let H {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : a ⟶ HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) :=
    exists_originalMarkedSourcePath K r v t
  exact ⟨⟨trace, fun r => (H r).choose, fun r => (H r).choose_spec⟩⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
