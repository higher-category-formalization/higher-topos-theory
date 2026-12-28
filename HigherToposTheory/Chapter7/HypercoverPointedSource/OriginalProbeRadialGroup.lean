module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeRadialBridge

/-! The native radial map on the completed point agrees with the
original raw radial map under its checked stage equivalence. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

private theorem basedMap_congr {D E : SSet.{u}} {f g : D ⟶ E}
    {x : D _⦋0⦌} {y : E _⦋0⦌} (h : f = g)
    (hf : f.app (op ⦋0⦌) x = y) (hg : g.app (op ⦋0⦌) x = y)
    (n : ℕ) (c : SimplicialHomotopyGroup D n x) :
    map f y hf c = map g y hg c := by
  subst g
  rfl

theorem originalProbeStageChartGroup_radial {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {X : C} (K : KanCat.{u}) {b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}
    (v : b.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) (n : ℕ)
    (c : SimplicialHomotopyGroup (OriginalProbeRaw K b) (n + 1) (originalProbeRawPoint K v)) :
    map (originalProbeRadial K b).hom _ rfl (originalProbeStageChartGroup K v n c) =
      map (originalRawSourceLeg K b) _ (originalProbeRadial_point K v).symm (uliftMap _ _ _ c) := by
  let e := (originalProbeRadial K b).hom
  let d := originalProbeStageChart K b
  let x := originalProbeStagePoint K v
  let y := e.app (op ⦋0⦌) x
  let hb := originalProbeStageChart_point K v
  let c' := uliftMap (OriginalProbeRaw K b) (n + 1) (originalProbeRawPoint K v) c
  have h := originalProbeStageChartGroup_apply K v n c
  calc
    _ = map e y rfl (map d x hb c') := congrArg (map e y rfl) h
    _ = map (d ≫ e) y _ c' := (map_comp d x hb e y rfl c').symm
    _ = _ := basedMap_congr (originalProbeRadial_chart K b) _ _ (n + 1) c'

end
end HigherToposTheory.HoyoisEquivalenceRecognition
