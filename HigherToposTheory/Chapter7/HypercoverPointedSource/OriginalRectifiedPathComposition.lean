module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourcePathComposition
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRectifiedRefinementPaths
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter1.SpacesComponents

/-! Evaluate the actual source tetrahedron at the literal starting point.
The class of the forward paths composes, and the prescribed trace is retained. -/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open HypercoverInitiality

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}

/-- A further strict refinement preserves the path class to the original
trace endpoint, with the same initial apex path. -/
theorem OriginalRectifiedRefinementPaths.path_comp
    {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op}
    {R : BoundedKanEvaluation i K} {w : BoundedSplitHypercover.Index J X}
    {v : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w).obj.left ⟶ constantCoefficient K.obj}
    {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    {t : Edge (sourceApexPoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w) v) z}
    (paths : OriginalRectifiedRefinementPaths K R w v t) (r : a ⟶ b)
    (s : b ⟶ HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w) :
    homMk (originalSourceRefinementPath K r (s.hom.left ≫ v)) ≫
      homMk ((paths.path (r ≫ s)).ofEq
        (congrArg (sourceApexPoint K a) (precomp_assoc_at K r s v)) rfl) =
      homMk (paths.path s) := by
  let Y := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj
  let : Y.KanComplex := (spaces.vertexEquiv _).property
  let p := homMk (originalSourceRefinementPath K s v)
  have : IsIso p := homotopyCategory_isGroupoid_of_kanComplex.all_isIso p
  have transport {x y y' z : Y _⦋0⦌} (e : Edge x y) (f : Edge y z)
      (h : y = y') : homMk (e.ofEq rfl h) ≫ homMk (f.ofEq h rfl) = homMk e ≫ homMk f := by
    subst y'
    rfl
  apply (cancel_epi p).1
  change homMk (originalSourceRefinementPath K s v) ≫ (_ ≫ _) = p ≫ _
  rw [← Category.assoc, originalSourceRefinementPath_comp]
  exact (transport _ _ _).trans ((paths.path_class (r ≫ s)).trans (paths.path_class s).symm)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
