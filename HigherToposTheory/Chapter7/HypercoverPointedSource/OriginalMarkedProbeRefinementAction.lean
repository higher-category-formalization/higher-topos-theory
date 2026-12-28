module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeRefinement
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeLegAction

/-! The original strict refinement acts on the compact probe
through its exact track with identity class at the moved vertex. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex HoyoisLocalizedComparison SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v))

/-- The compact probe refinement acts by a based representative with
the original completed precomposition and an identity pointing class. -/
theorem exists_originalMarkedProbeRefinementAction (hl : exactMarkedTriangleFamily K a v l)
    (hv : originalMarkedPointedVertexFamily K a v l) (n : ℕ) {j k : MarkedSource a} (f : j ⟶ k) :
    let A := markValue K a k
    let B := markValue K a j
    let x := originalStrictMarkPoint K a v k
    let y := originalStrictMarkPoint K a v j
    let d := spacesHom (sourceStageRefinement K f.hom.left)
    ∃ (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) x = y) (H : SSet.Homotopy g.hom d.hom),
      homMk ((SliceClassification.homEdge H x).ofEq hg (originalMarkedRefinement_point K a v f)) = 𝟙 _ ∧
      ∀ c : (originalMarkedProbeDiagram K a v l n).obj (op k),
        originalMarkedProbeStage K a v l hv n j ((originalMarkedProbeDiagram K a v l n).map f.op c) =
          map g.hom y hg (originalMarkedProbeStage K a v l hv n k c) := by
  intro A B x y d
  obtain ⟨g, hg, H, ht, h⟩ := exists_originalMarkedPointedRefinementAction K a v l f hv hl
  refine ⟨g, hg, H, ht, fun c => ?_⟩
  let F := (originalMarkedProbeDiagram K a v l n).map f.op
  let e := originalMarkedPointedRefinement K a v l f hv
  let post (d : originalPointedObject (Y := sourceSphere n) (sourceSphereVertex n) ⟶
    originalPointedObject (Y := A) x) := d ≫ homMk e
  let castS := Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_vertex K a v l hv k))
  let castT := Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_vertex K a v l hv j))
  unfold originalMarkedProbeStage originalPointedProbeGroup
  exact probe_trans_action (fun c => F c) castS castT (originalPointedProbeHomDown n x)
    (originalPointedProbeHomDown n y) post (originalPointedSphereHomEquiv n x) (originalPointedSphereHomEquiv n y)
    (map g.hom y hg) (originalMarkedProbeRefinement_hom K a v l hv n f) (h n) c

end
end HigherToposTheory.HoyoisEquivalenceRecognition
