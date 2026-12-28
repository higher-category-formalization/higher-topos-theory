module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRectifiedPathComposition
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRectifiedRefinementPaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter7.BoundedHypercoverColimit

/-! Restrict the prescribed apex paths to the actual strict marked
refinement diagram, using the sealed canonical apex composition law. -/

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
set_option maxHeartbeats 150000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op}
  {K : KanCat.{u}} {R : BoundedKanEvaluation i K} {w : BoundedSplitHypercover.Index J X}
  {v : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w).obj.left ⟶ constantCoefficient K.obj}
  {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
  {t : Edge (sourceApexPoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w) v) z}

private theorem strictMarkedPoint_compat
    {j k : MarkedSource (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w)} (f : j ⟶ k) :
    j.obj.hom.hom.left ≫ v =
      f.hom.left.hom.left ≫ (k.obj.hom.hom.left ≫ v) := by
  have h := congrArg (fun r : j.obj.left ⟶ HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w => r.hom.left)
    (Over.w f.hom)
  exact (congrArg (· ≫ v) h.symm).trans (Category.assoc _ _ _)

/-- The actual original marked triangle identifies the two specified apex
paths after transport by the literal refinement. -/
theorem strictMarkedTrace_path_comp (paths : OriginalRectifiedRefinementPaths K R w v t)
    {j k : MarkedSource (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w)} (f : j ⟶ k) :
    homMk (originalSourceRefinementPath K f.hom.left (k.obj.hom.hom.left ≫ v)) ≫
      homMk ((paths.path j.obj.hom).ofEq
        (congrArg (sourceApexPoint K j.obj.left) (strictMarkedPoint_compat f)) rfl) =
      homMk (paths.path k.obj.hom) := by
  let r := f.hom.left
  let s := k.obj.hom
  have replace (m : j.obj.left ⟶ HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w) (hm : r ≫ s = m)
      (e : m.hom.left ≫ v = r.hom.left ≫ (s.hom.left ≫ v)) :
      homMk (originalSourceRefinementPath K r (s.hom.left ≫ v)) ≫
        homMk ((paths.path m).ofEq (congrArg (sourceApexPoint K j.obj.left) e) rfl) =
        homMk (paths.path s) := by
    subst m
    exact OriginalRectifiedRefinementPaths.path_comp K paths r s
  exact replace j.obj.hom (Over.w f.hom) (strictMarkedPoint_compat f)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
