module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedRefinementChart

/-! Identify the points of the colimiting probe cocone using the
literal marked stage points and the canonical source anchor. -/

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
set_option maxHeartbeats 170000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v))

private abbrev markValue (j : MarkedSource a) := markedWithApex_value K a (.inl j)
private abbrev anchorValue (_a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)

private abbrev originalMarkedAnchorEquation :=
  colimitConeApex (sourcePointedRightCone K a v l) =
    kanPointVertex (pointHom (Y := anchorValue K a) (sourceApexPoint K a v))

private theorem originalMarkedProbe_vertex (hv : originalMarkedPointedVertexFamily K a v l)
    (j : MarkedSource a) :
    (colimitConeDiagram (sourceLiftedPointedCone K a v l)).app (op ⦋0⦌) (liftedStrictMarkVertex a j) =
      ULift.up (kanPointVertex (pointHom (Y := markValue K a j) (originalStrictMarkPoint K a v j))) := by
  let c := sourcePointedRightCone K a v l
  let t := liftedStrictMarkVertex a j
  have e := liftPointedRightCone_base c
  let F (f : liftedMarkedSlice a ⟶ PSup.{u}) : PSup.{u} _⦋0⦌ := f.app (op ⦋0⦌) t
  exact (congrArg F e).trans (congrArg ULift.up (hv j))

private theorem originalMarkedProbe_apex (ha : originalMarkedAnchorEquation K a v l) :
    colimitConeApex (sourceLiftedPointedCone K a v l) =
      ULift.up (kanPointVertex (pointHom (Y := anchorValue K a) (sourceApexPoint K a v))) :=
  (liftPointedRightCone_apex (sourcePointedRightCone K a v l)).trans (congrArg ULift.up ha)

private abbrev probeVertexType (n : ℕ) (x : PSup.{u} _⦋0⦌) :=
  (originalProbeFunctor.{u} n).obj (HomotopyCategory.mk x)

private def originalMarkedProbeStage (hv : originalMarkedPointedVertexFamily K a v l)
    (n : ℕ) (j : MarkedSource a) :
    (originalMarkedProbeDiagram K a v l n).obj (op j) ≃
      SimplicialHomotopyGroup (markValue K a j).obj (n + 1) (originalStrictMarkPoint K a v j) :=
  (Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_vertex K a v l hv j))).trans
    (originalPointedProbeGroup n (originalStrictMarkPoint K a v j))

private def originalMarkedProbeAnchor (ha : originalMarkedAnchorEquation K a v l) (n : ℕ) :
    (originalMarkedProbeCocone K a v l n).pt ≃
      SimplicialHomotopyGroup (anchorValue K a).obj (n + 1) (sourceApexPoint K a v) :=
  (Equiv.cast (congrArg (probeVertexType n) (originalMarkedProbe_apex K a v l ha))).trans
    (originalPointedProbeGroup n (sourceApexPoint K a v))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
