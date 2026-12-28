module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictKanFiber
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedKanChart
import all HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory

/-! The ordinary strict comparison at the two original vertices computes
the group through the original completed sphere restriction. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories SimplicialComponents
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

private abbrev strictVertexObject {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :=
  SSet.HomotopyCategory.mk (strictVertex kPoint (originallyPointed y))

private abbrev comparedVertexObject {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :=
  (mapHomotopyCategory pointedKanComparison).obj (strictVertexObject y)

private abbrev D := ForgetEnrichment SSet.{u+1} strictPointedKan.{u}

private theorem strictVertexComponent_eq {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :
    (nerveHomotopyCategoryToComponents D).obj (strictVertexObject y) =
      SimplicialComponents.of (show D from originallyPointed y) := by
  rw [nerveHomotopyCategoryToComponents_obj]
  apply congrArg SimplicialComponents.of
  have h := (coherentNerveVertexEquiv strictPointedKan).apply_symm_apply (originallyPointed y)
  rw [coherentNerveVertexEquiv_eval] at h
  exact h

private def strictVertexHomComponents {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌) :
    (strictVertexObject z ⟶ strictVertexObject y) ≃
      π₀ (originallyPointed z ⟶[SSet.{u+1}] originallyPointed y) :=
  ((Functor.FullyFaithful.ofFullyFaithful (nerveHomotopyCategoryToComponents D)).homEquiv.trans
    (Equiv.cast (congrArg₂ (fun (A B : ComponentCategory D) => (A ⟶ B)) (strictVertexComponent_eq z) (strictVertexComponent_eq y)))).trans
    (SimplicialComponents.homEquiv (show D from originallyPointed z) (show D from originallyPointed y))


end
end HigherToposTheory.HoyoisEquivalenceRecognition
