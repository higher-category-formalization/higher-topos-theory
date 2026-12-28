module
public import HigherToposTheory.Chapter7.HypercoverIndex
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
public import HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeRadialBridge
public import Mathlib.CategoryTheory.Limits.IsLimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeRadialBridge

/-! The exact pointed probe comparison data consumed by the ordinary
raw sphere colimit. Both action fields retain their full track. -/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj)

abbrev originalProbeMarkedMap (j : OriginalProbeMarks a) :=
  j.obj.hom.hom.left ≫ v

abbrev originalProbeMarkedPoint (j : OriginalProbeMarks a) :=
  originalProbeStagePoint K (originalProbeMarkedMap K v j)

abbrev originalProbeNativeAnchor :=
  (originalProbeRadial K a).hom.app (op ⦋0⦌) (originalProbeStagePoint K v)

theorem originalProbeMarkedRefinement_point {j k : OriginalProbeMarks a} (f : j ⟶ k) :
    (originalProbeRefinement K f.hom.left).hom.app (op ⦋0⦌) (originalProbeMarkedPoint K v k) =
      originalProbeMarkedPoint K v j :=
  (originalStageRefinement_point K f.hom.left (originalProbeMarkedMap K v k)).trans (by
    have h := congrArg (fun g : j.obj.left ⟶ a => g.hom.left) (Over.w f.hom)
    exact congrArg (originalProbeStagePoint K)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) h)))

/-- A colimiting compact probe on the original marked source with the
stage and apex groups read through its prescribed pointed tracks. -/
structure OriginalMarkedProbeComparison (n : ℕ) where
  diagram : (OriginalProbeMarks a)ᵒᵖ ⥤ Type (u + 2)
  cone : Cocone diagram
  colimit : IsColimit cone
  stage (j : OriginalProbeMarks a) :
    diagram.obj (op j) ≃ SimplicialHomotopyGroup (originalProbeStageValue K j.obj.left).obj
      (n + 1) (originalProbeMarkedPoint K v j)
  apex : cone.pt ≃ SimplicialHomotopyGroup (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj
    (n + 1) (originalProbeNativeAnchor K v)
  refinement {j k : OriginalProbeMarks a} (f : j ⟶ k) :
    let x := originalProbeMarkedPoint K v k
    let y := originalProbeMarkedPoint K v j
    let d := originalProbeRefinement K f.hom.left
    ∃ (g : originalProbeStageValue K k.obj.left ⟶ originalProbeStageValue K j.obj.left)
      (hg : g.hom.app (op ⦋0⦌) x = y) (H : SSet.Homotopy g.hom d.hom),
      homMk ((SliceClassification.homEdge H x).ofEq hg (originalProbeMarkedRefinement_point K v f)) = 𝟙 _ ∧
      ∀ c : diagram.obj (op k), stage j (diagram.map f.op c) = map g.hom y hg (stage k c)
  leg (j : OriginalProbeMarks a) :
    let x := originalProbeMarkedPoint K v j
    let y := originalProbeNativeAnchor K v
    let d := originalProbeRadial K j.obj.left
    ∃ (g : originalProbeStageValue K j.obj.left ⟶ spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K))
      (hg : g.hom.app (op ⦋0⦌) x = y) (H : SSet.Homotopy g.hom d.hom),
      homMk ((SliceClassification.homEdge H x).ofEq hg rfl) = homMk (originalProbeForward K j.obj.hom v) ∧
      ∀ c : diagram.obj (op j), apex (cone.ι.app (op j) c) = map g.hom y hg (stage j c)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
