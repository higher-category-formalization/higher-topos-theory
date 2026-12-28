module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalStrictSphereProbeColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalStrictMarkRefinementTriangle
import all HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import all HigherToposTheory.Chapter7.ArrowsOverEdgeFibres

/-! The reindexing of compact probe components keeps the literal
strict marked arrow through both universe changes. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))

private abbrev strictMarkNerveIndex :=
  AsSmall.up ⋙ toNerveHomotopyCategory (AsSmall.{u+1} (MarkedSource a)ᵒᵖ) ⋙
    mapHomotopyCategory (OrdinaryNerveAdjunction.asSmallNerveIso (MarkedSource a)ᵒᵖ).inv

private theorem strictMarkNerveIndex_map {j k : MarkedSource a} (f : j ⟶ k) :
    (strictMarkNerveIndex a).map f.op = homMk (nerve.edgeMk f.op) := by
  let F := OrdinaryNerveAdjunction.asSmallNerveIso (MarkedSource a)ᵒᵖ
  let e := nerve.edgeMk ((AsSmall.up : (MarkedSource a)ᵒᵖ ⥤ AsSmall.{u+1} (MarkedSource a)ᵒᵖ).map f.op)
  change (mapHomotopyCategory F.inv).map (homMk e) = _
  refine (mapHomotopyCategory_map_homMk F.inv e).trans ?_
  apply congrArg homMk
  apply Edge.ext
  change ComposableArrows.mk₁ ((AsSmall.up : (MarkedSource a)ᵒᵖ ⥤ AsSmall.{u+1} (MarkedSource a)ᵒᵖ).map f.op) ⋙
      AsSmall.down = ComposableArrows.mk₁ f.op
  exact ComposableArrows.ext₁ rfl rfl rfl

/-- The ordinary compact probe index preserves the given strict mark,
with the same simplex under the two prescribed lifts. -/
theorem strictSphereProbeIndex_map {j k : MarkedSource a} (f : j ⟶ k) :
    (strictSphereProbeIndex a).map f.op = homMk (edgeULiftUp.{u+3} (originalStrictMarkEdge a f)) := by
  let H := homotopyCategoryULiftUp.{u+2} (nerve (MarkedSource a)ᵒᵖ)
  let M := strictMarkedComponentFunctor a
  let L := homotopyCategoryULiftUp.{u+3} (coherentMarkedSlice a)
  change L.map (M.map (H.map ((strictMarkNerveIndex a).map f.op))) = _
  rw [strictMarkNerveIndex_map, homotopyCategoryULiftUp_map]
  have h := mapHomotopyCategory_map_homMk (strictMarkedSourceSlice a) (edgeULiftUp.{u+2} (nerve.edgeMk f.op))
  exact (congrArg L.map h).trans (homotopyCategoryULiftUp_map _ _)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
