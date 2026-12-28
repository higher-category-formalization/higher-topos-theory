module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeLeg

/-! The full pointed leg of the colimiting probe produces the
strict based map with the literal canonical forward track. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex HoyoisLocalizedComparison SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option maxRecDepth 2048

private theorem probe_trans_action {S T X Y H G M N : Type*}
    (l : S → T) (s : S ≃ X) (t : T ≃ Y) (x : X ≃ H) (y : Y ≃ G) (e : H → G)
    (E : H ≃ M) (F : G ≃ N) (g : M → N)
    (he : ∀ c, y (t (l c)) = e (x (s c))) (hg : ∀ d, F (e d) = g (E d)) (c : S) :
    (t.trans (y.trans F)) (l c) = g ((s.trans (x.trans E)) c) := by
  simp only [Equiv.trans_apply]
  exact (congrArg (F : G → N) (he c)).trans (hg (x (s c)))

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v))

/-- The action of the actual compact probe leg on spheres is given by
a strict map with the prescribed original forward pointing path. -/
theorem exists_originalMarkedProbeLegAction (hl : exactMarkedTriangleFamily K a v l)
    (hv : originalMarkedPointedVertexFamily K a v l)
    (ha : originalMarkedAnchorEquation K a v l) (n : ℕ) (j : MarkedSource a) :
    let A := markValue K a j
    let B := anchorValue K a
    let x := originalStrictMarkPoint K a v j
    let y := sourceApexPoint K a v
    let f := spacesHom (originalComponentLeg K j.obj.left)
    ∃ (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) x = y) (H : SSet.Homotopy g.hom f.hom),
      homMk ((SliceClassification.homEdge H x).ofEq hg rfl) = homMk (originalSourceRefinementPath K j.obj.hom v) ∧
      ∀ c : (originalMarkedProbeDiagram K a v l n).obj (op j),
        originalMarkedProbeAnchor K a v l ha n ((originalMarkedProbeCocone K a v l n).ι.app (op j) c) =
          map g.hom y hg (originalMarkedProbeStage K a v l hv n j c) := by
  intro A B x y f
  obtain ⟨g, hg, H, ht, h⟩ := exists_originalMarkedPointedLegAction K a v l j hl ha (hv j)
  refine ⟨g, hg, H, ht, fun c => ?_⟩
  let L := (originalMarkedProbeCocone K a v l n).ι.app (op j)
  let e := originalMarkedPointedLeg K a v l j ha (hv j)
  let post (d : originalPointedObject (Y := sourceSphere n) (sourceSphereVertex n) ⟶
    originalPointedObject (Y := A) x) := d ≫ homMk e
  let castS := Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_vertex K a v l hv j))
  let castT := Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_apex K a v l ha))
  unfold originalMarkedProbeStage originalMarkedProbeAnchor originalPointedProbeGroup
  exact probe_trans_action (fun c => L c) castS castT (originalPointedProbeHomDown n x)
    (originalPointedProbeHomDown n y) post (originalPointedSphereHomEquiv n x) (originalPointedSphereHomEquiv n y)
    (map g.hom y hg) (originalMarkedProbeLeg_hom K a v l hv ha n j) (h n) c

end
end HigherToposTheory.HoyoisEquivalenceRecognition
