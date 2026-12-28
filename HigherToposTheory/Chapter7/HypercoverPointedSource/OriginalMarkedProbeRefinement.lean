module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeLeg
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedRefinementAction

/-! Read compact probe transition maps at the literal moving
strict marked vertices. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex HoyoisLocalizedComparison SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 230000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) {j k : MarkedSource a}

private abbrev liftedProbeRefinement (f : j ⟶ k) :=
  (edgeULiftUp.{u+3} (originalStrictMarkEdge a f)).map (colimitConeDiagram (sourceLiftedPointedCone K a v l))

private theorem originalMarkedProbeRefinement_edge (hv : originalMarkedPointedVertexFamily K a v l) (f : j ⟶ k) :
    (liftedProbeRefinement K a v l f).ofEq
      (originalMarkedProbe_vertex K a v l hv k) (originalMarkedProbe_vertex K a v l hv j) =
    edgeULiftUp.{u+3} (originalMarkedPointedRefinement K a v l f hv) := by
  apply Edge.ext
  let t := edgeULiftUp.{u+3} (originalStrictMarkEdge a f)
  exact congrArg (fun m : liftedMarkedSlice a ⟶ PSup.{u} => m.app (op ⦋1⦌) t.edge)
    (liftPointedRightCone_base (sourcePointedRightCone K a v l))

private theorem originalMarkedProbeDiagram_map (n : ℕ) (f : j ⟶ k) :
    (originalMarkedProbeDiagram K a v l n).map f.op =
      (originalProbeFunctor n).map (homMk (liftedProbeRefinement K a v l f)) := by
  let q := colimitConeDiagram (sourceLiftedPointedCone K a v l)
  let t := edgeULiftUp.{u+3} (originalStrictMarkEdge a f)
  have h := strictSphereProbeIndex_map a f
  have hh := congrArg (fun g => (originalProbeFunctor n).map ((mapHomotopyCategory q).map g)) h
  exact hh.trans (congrArg (originalProbeFunctor n).map (mapHomotopyCategory_map_homMk q t))

/-- On the literal strict marked transition the lifted probe acts by
ordinary postcomposition with the original pointed refinement. -/
theorem originalMarkedProbeRefinement_hom (hv : originalMarkedPointedVertexFamily K a v l)
    (n : ℕ) (f : j ⟶ k) (c : (originalMarkedProbeDiagram K a v l n).obj (op k)) :
    let x := originalStrictMarkPoint K a v k
    let y := originalStrictMarkPoint K a v j
    let e := originalMarkedPointedRefinement K a v l f hv
    let d := Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_vertex K a v l hv k)) c
    originalPointedProbeHomDown n y
      (Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_vertex K a v l hv j))
        ((originalMarkedProbeDiagram K a v l n).map f.op c)) =
      originalPointedProbeHomDown n x d ≫ homMk e := by
  intro x y e d
  rw [originalMarkedProbeDiagram_map]
  let g := liftedProbeRefinement K a v l f
  have h := probeVertexCast_map n g (originalMarkedProbe_vertex K a v l hv k)
    (originalMarkedProbe_vertex K a v l hv j) c
  rw [originalMarkedProbeRefinement_edge K a v l hv f] at h
  change originalPointedProbeHomDown n y
      (Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_vertex K a v l hv j))
        ((originalProbeFunctor n).map (homMk g) c)) = _
  exact (congrArg (originalPointedProbeHomDown n y) h).trans (originalPointedProbeHomAction x y e n d)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
