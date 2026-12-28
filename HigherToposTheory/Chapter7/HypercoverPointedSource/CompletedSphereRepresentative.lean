module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedSphereFiber
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RectifiedSphereClasses
import all HigherToposTheory.Chapter5.FilteredRelativeProbes
import all HigherToposTheory.Chapter5.FilteredRelativeClasses

/-! Restriction from the completed sphere sends a literal strictly based
representative to its original finite sphere restriction. -/

open CategoryTheory Limits Opposite MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open FilteredRelativeProbes SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

private def restrictCompletedSphereRepresentative {Z : SSet.{u}} (n : ℕ) (b : (Δ[0] : SSet.{u}) ⟶ Z)
    (a : {f : (sourceSphere n).obj ⟶ Z // completedSpherePoint n ≫ f = b}) :
    {f : (∂Δ[n + 2] : SSet.{u}) ⟶ Z // spherePoint (n + 1) ≫ f = b} :=
  ⟨exInfinityUnit.app _ ≫ a.val, (Category.assoc _ _ _).symm.trans a.property⟩

private theorem completedSphereFiberRestriction_vertex {Z : SSet.{u}} (n : ℕ) (b : (Δ[0] : SSet.{u}) ⟶ Z)
    (a : {f : (sourceSphere n).obj ⟶ Z // completedSpherePoint n ≫ f = b}) :
    (completedSphereFiberRestriction n b).app (op ⦋0⦌) (FilteredRelativeProbes.vertex (completedSpherePoint n) b a) =
      FilteredRelativeProbes.vertex (spherePoint (n + 1)) b (restrictCompletedSphereRepresentative n b a) := by
  apply fst_vertex_injective
  let p := (MonoidalClosed.pre (spherePoint (n + 1))).app Z
  let q := (MonoidalClosed.pre (completedSpherePoint n)).app Z
  let P := functionSpaceDiagramPoint b
  let i := exInfinityUnit.app (∂Δ[n + 2] : SSet.{u})
  have h : completedSphereFiberRestriction n b ≫ pullback.fst p P =
      pullback.fst q P ≫ (MonoidalClosed.pre i).app Z :=
    pullback.lift_fst _ _ _
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (FilteredRelativeProbes.vertex (completedSpherePoint n) b a)
  refine hv.trans ?_
  change ((MonoidalClosed.pre i).app Z).app (op ⦋0⦌)
      ((pullback.fst q P).app (op ⦋0⦌) (FilteredRelativeProbes.vertex (completedSpherePoint n) b a)) =
    (pullback.fst p P).app (op ⦋0⦌) (FilteredRelativeProbes.vertex _ _ _)
  rw [FilteredRelativeProbes.vertex_fst, FilteredRelativeProbes.vertex_fst]
  exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (functionSpaceDiagramPoint_pre i a.val))

/-- The equivalence on the completed sphere sends a strict based map to
its finite sphere class with no change of representative. -/
theorem completedSphereFiberGroupEquiv_classOf {Z : SSet.{u}} [Z.KanComplex] (n : ℕ)
    (b : (Δ[0] : SSet.{u}) ⟶ Z)
    (a : {f : (sourceSphere n).obj ⟶ Z // completedSpherePoint n ≫ f = b}) :
    completedSphereFiberGroupEquiv n b (classOf (completedSpherePoint n) b a) =
      sphereClass (restrictCompletedSphereRepresentative n b a).val
        (pointedProbe_base (restrictCompletedSphereRepresentative n b a)) :=
  (congrArg (restrictionClassesHomotopyGroupEquiv Z (n + 1) b)
    (congrArg π₀.mk (completedSphereFiberRestriction_vertex n b a))).trans
      (restrictionClassesHomotopyGroupEquiv_apply Z (n + 1) b _)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
