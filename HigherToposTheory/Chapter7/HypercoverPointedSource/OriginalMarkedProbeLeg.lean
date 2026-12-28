module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeCoordinates
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedLegAction

/-! Read the compact probe leg through the very same original
pointed edge and its prescribed homotopy. -/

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

private theorem probeVertexCast_map (n : ℕ) {x y x' y' : PSup.{u} _⦋0⦌}
    (e : Edge x y) (hx : x = x') (hy : y = y') (c : probeVertexType n x) :
    Equiv.cast (congrArg (probeVertexType n) hy) ((originalProbeFunctor n).map (homMk e) c) =
      (originalProbeFunctor n).map (homMk (e.ofEq hx hy)) (Equiv.cast (congrArg (probeVertexType n) hx) c) := by
  subst x' y'
  rfl

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v))

private theorem originalMarkedProbeLeg_edge (hv : originalMarkedPointedVertexFamily K a v l)
    (ha : originalMarkedAnchorEquation K a v l) (j : MarkedSource a) :
    (colimitConeLeg (sourceLiftedPointedCone K a v l) (liftedStrictMarkVertex a j)).ofEq
      (originalMarkedProbe_vertex K a v l hv j) (originalMarkedProbe_apex K a v l ha) =
    edgeULiftUp.{u+3} (originalMarkedPointedLeg K a v l j ha (hv j)) := by
  apply Edge.ext
  exact liftPointedRightCone_leg_edge (sourcePointedRightCone K a v l) (strictMarkVertex a j)

/-- The lifted compact probe leg acts by ordinary postcomposition
with the actual original pointed leg. -/
theorem originalMarkedProbeLeg_hom (hv : originalMarkedPointedVertexFamily K a v l)
    (ha : originalMarkedAnchorEquation K a v l) (n : ℕ) (j : MarkedSource a)
    (c : (originalMarkedProbeDiagram K a v l n).obj (op j)) :
    let x := originalStrictMarkPoint K a v j
    let y := sourceApexPoint K a v
    let e := originalMarkedPointedLeg K a v l j ha (hv j)
    let d := Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_vertex K a v l hv j)) c
    originalPointedProbeHomDown n y
      (Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_apex K a v l ha))
        ((originalMarkedProbeCocone K a v l n).ι.app (op j) c)) =
      originalPointedProbeHomDown n x d ≫ homMk e := by
  intro x y e d
  let g := colimitConeLeg (sourceLiftedPointedCone K a v l) (liftedStrictMarkVertex a j)
  have h := probeVertexCast_map n g (originalMarkedProbe_vertex K a v l hv j)
    (originalMarkedProbe_apex K a v l ha) c
  rw [originalMarkedProbeLeg_edge K a v l hv ha j] at h
  change originalPointedProbeHomDown n y
      (Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_apex K a v l ha))
        ((originalProbeFunctor n).map (homMk g) c)) = _
  exact (congrArg (originalPointedProbeHomDown n y) h).trans (originalPointedProbeHomAction x y e n d)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
