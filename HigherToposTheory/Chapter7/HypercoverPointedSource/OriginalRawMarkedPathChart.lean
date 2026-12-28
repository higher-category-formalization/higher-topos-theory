module

public import HigherToposTheory.Chapter7.HypercoverPointedSource.RawMarkedPathChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawMarkedPaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawMarkedApexCoordinates
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRectifiedRefinementPaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.BoundedHypercoverColimit
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
public import HigherToposTheory.Chapter7.HypercoverPointedSource.RawSourceRefinementTransport
public import HigherToposTheory.Chapter7.HypercoverIndex

/-! The transport data shared by the exact canonical trace and the
strict sphere source cocone. -/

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
set_option maxHeartbeats 185000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : a.obj.left ⟶ constantCoefficient K.obj)

variable {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op}
  {R : BoundedKanEvaluation i K} {w : BoundedSplitHypercover.Index J X}
  {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
  {p : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w).obj.left ⟶ constantCoefficient K.obj}
  {t : Edge (sourceApexPoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w) p) z}

/-- Use the already chosen paths of the exact rectified comparison. -/
def originalRawMarkedPathChart (paths : OriginalRectifiedRefinementPaths K R w p t) :
    OriginalRawMarkedPathChart (markedRawApexPoint K p) _
      (markedRawRefinement K p) (markedRawApexPoint_refine K p) z where
  path := markedRawPath K paths
  refinement := markedRawPath_refinement K paths

end
end HigherToposTheory.HoyoisEquivalenceRecognition
