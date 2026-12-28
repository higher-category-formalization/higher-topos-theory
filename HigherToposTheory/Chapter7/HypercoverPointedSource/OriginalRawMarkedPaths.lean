module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedTracePaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawPathReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawSourceRefinementTransport
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRectifiedRefinementPaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.BoundedHypercoverColimit

import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawMarkedApexCoordinates

/-! The original marked apex paths give the compatible moving raw paths
used by the strict sphere colimit. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverInitiality HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 165000

private theorem marked_comp_transport {Y : SSet.{u}} {x x' y y' a a' z : Y _⦋0⦌}
    (f : Edge x y) (f' : Edge x' y') (g : Edge a z) (h : Edge x z)
    (hx : x = x') (hy : y = y') (ha : a = a')
    (hg : a = y) (hg' : a' = y') (hf : f.edge = f'.edge)
    (hcomp : homMk f ≫ homMk (g.ofEq hg rfl) = homMk h) :
    homMk f' ≫ homMk ((g.ofEq ha rfl).ofEq hg' rfl) = homMk (h.ofEq hx rfl) := by
  subst x' y' a' a
  obtain rfl : f = f' := Edge.ext hf
  exact hcomp

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u})

variable {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op}
  {R : BoundedKanEvaluation i K} {w : BoundedSplitHypercover.Index J X}
  {z : (Y (J := J) (X := X) K) _⦋0⦌}
  {p : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w).obj.left ⟶ constantCoefficient K.obj}
  {t : Edge (sourceApexPoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w) p) z}

private def markedRawPath (paths : OriginalRectifiedRefinementPaths K R w p t)
    (j : MarkedSource (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w)) : Edge (markedRawApexPoint K p j) z :=
  (paths.path j.obj.hom).ofEq (sourceApexPoint_eq_raw K _ _) rfl

/-- The chosen raw marked paths retain the prescribed apex class and the
literal moving original refinement on every strict marked leg. -/
theorem markedRawPath_refinement (paths : OriginalRectifiedRefinementPaths K R w p t)
    {j k : MarkedSource (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) w)} (f : j ⟶ k) :
    homMk (markedRawRefinement K p f) ≫
      homMk ((markedRawPath K paths j).ofEq (markedRawApexPoint_refine K p f) rfl) =
      homMk (markedRawPath K paths k) := by
  let q := k.obj.hom.hom.left ≫ p
  have hy := sourceApexPoint_eq_raw K j.obj.left (f.hom.left.hom.left ≫ q)
  have hm := strictMarkedTrace_path_comp paths f
  have he := (originalRawSourceRefinementHomotopy_edge K f.hom.left q).symm
  exact marked_comp_transport (originalSourceRefinementPath K f.hom.left q) (markedRawRefinement K p f)
    (paths.path j.obj.hom) (paths.path k.obj.hom)
    (sourceApexPoint_eq_raw K _ _) hy (sourceApexPoint_eq_raw K _ _)
    (congrArg (sourceApexPoint K j.obj.left) (strictMarkedPoint_compat f))
    (markedRawApexPoint_refine K p f) he hm

end
end HigherToposTheory.HoyoisEquivalenceRecognition
