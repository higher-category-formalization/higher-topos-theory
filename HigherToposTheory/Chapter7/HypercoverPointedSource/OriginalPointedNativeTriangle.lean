module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedOppositeInterval
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedIntervalTriangle
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedKanVertex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedMarkedEdges
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedTriangleUniverse

/-! Lift the actual opposite triangle with its original intervals and
the original Kan edge maps preserved. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers EnrichedFunctorCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

private theorem liftedKanMap_point {A B : KanCat.{u}} (f : A ⟶ B) :
    pointOf (D := KOp.{u}) (liftKanMap f) =
      ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ) f.op)) := rfl

private theorem liftedKanMap_edge_unlift {A B : KanCat.{u}} (f : A ⟶ B) :
    SSet.yonedaEquiv.symm (simplicialNerveEdge (liftKanMap f)).edge ≫ kanOppNerveIso.{u}.hom =
      ordinaryIntervalEdge f.op := by
  let e := coherentNerveEdgeEquiv (C := KOp.{u}) (op B) (op A)
  let s := strictCoherentEdge (D := KOp.{u}) (liftKanMap f)
  have h := (strictCoherentEdge_point (D := KOp.{u}) (liftKanMap f)).trans (liftedKanMap_point f)
  have hs := (congrArg e.symm h).symm.trans (e.symm_apply_apply s)
  exact (congrArg (fun k => k.val ≫ kanOppNerveIso.{u}.hom) hs.symm).trans
    (ordinaryIntervalEdge_lift f.op)

private abbrev raisedOppositeTriangle (T : spaces.{u} _⦋2⦌) :=
  SSet.yonedaEquiv.symm (liftedTriangle (KanCat.{u}ᵒᵖ) (reversedKanTriangle KanCat.{u} T))

private abbrev originalNativeInterval {B : KanCat.{u}} (T : spaces.{u} _⦋2⦌)
    (h₀ : T.obj (node 0) = onePointSpace.{u}) (h₂ : T.obj (node 2) = B) :
    (Δ[1] : SSet.{u}) ⟶ (ihom onePointSpace.{u}.obj).obj B.obj :=
  nativeTriangleInterval T ≫ eqToHom (congrArg₂ (fun X Y : KanCat.{u} => X ⟶[SSet.{u}] Y) h₀ h₂)

/-- The raised opposite leg has the entire original pointing
interval after changing to the prescribed endpoint coordinates. -/
theorem raisedOppositeTriangle_path {B : KanCat.{u}} (T : spaces.{u} _⦋2⦌)
    (h₀ : T.obj (node 0) = onePointSpace.{u}) (h₂ : T.obj (node 2) = B) :
    ∃ k : ((SSet.yonedaEquiv (raisedOppositeTriangle T)).obj (node 0) ⟶[SSet.{u+1}]
        (SSet.yonedaEquiv (raisedOppositeTriangle T)).obj (node 2)) = L.obj ((ihom onePointSpace.{u}.obj).obj B.obj),
      coherentNerveTrianglePath (raisedOppositeTriangle T) ≫ eqToHom k =
        pointedIntervalLift (originalNativeInterval T h₀ h₂) := by
  let U := reversedKanTriangle KanCat.{u} T
  let C := (SSet.yonedaEquiv (raisedOppositeTriangle T)).obj (node 0)
  let D := (SSet.yonedaEquiv (raisedOppositeTriangle T)).obj (node 2)
  let k₀ : (C ⟶[SSet.{u+1}] D) = L.obj (T.obj (node 0) ⟶[SSet.{u}] T.obj (node 2)) := by
    exact congrArg₂ (fun X Y : KOp.{u} => X ⟶[SSet.{u+1}] Y)
      (liftedTriangle_obj (KanCat.{u}ᵒᵖ) U 0)
      (liftedTriangle_obj (KanCat.{u}ᵒᵖ) U 2)
  let h := congrArg₂ (fun X Y : KanCat.{u} => X ⟶[SSet.{u}] Y) h₀ h₂
  refine ⟨k₀.trans (congrArg L.obj h), ?_⟩
  have hcomp := eqToHom_trans k₀ (congrArg L.obj h)
  rw [← hcomp, ← Category.assoc]
  have hm := liftedTriangle_path_eq (KanCat.{u}ᵒᵖ) U
  change coherentNerveTrianglePath (raisedOppositeTriangle T) ≫ eqToHom k₀ =
    pointedIntervalLift (nativeTriangleInterval U) at hm
  rw [hm, nativeTriangleInterval_opposite KanCat T]
  have mapCast {X Y : SSet.{u}} (e : X = Y) :
      eqToHom (congrArg L.obj e) = L.map (eqToHom e) := by
    cases e
    exact (L.map_id X).symm
  have hk := mapCast h
  rw [hk]
  change ((uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ L.map (nativeTriangleInterval T)) ≫ L.map (eqToHom h) =
    (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ L.map (nativeTriangleInterval T ≫ eqToHom h)
  rw [Category.assoc, L.map_comp]

end
end HigherToposTheory.HoyoisEquivalenceRecognition
