module

public import HigherToposTheory.Chapter5.LocalizationColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.AdjunctionTriangleComponents

/-!
# A homotopy-category criterion for the counit mate

The universal unit of the opposite adjunction transposes morphisms by the
specified counit in the original direction. The ordinary Yoneda criterion
applies to the composite whose triangle uses that counit.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.mapHomotopyCategory
local notation "hobj" => SSet.HomotopyCategory.mk

private def reverseHomEquiv {X : SSet.{u}} (a b : X _⦋0⦌) :
    (hobj a ⟶ hobj b) ≃ (hobj (opObjEquiv.symm b : X.op _⦋0⦌) ⟶ hobj (opObjEquiv.symm a)) :=
  (pointOrdinary a b).symm.trans (((Iso.refl _).homCongr (geometricHomOppositeIso a b).symm).trans
    (pointOrdinary _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem reverseHomEquiv_homMk {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) :
    reverseHomEquiv a b (homMk e) = homMk (opEdge e) := by
  change pointOrdinary _ _ (𝟙 _ ≫ (pointOrdinary a b).symm (homMk e) ≫
    (geometricHomOppositeIso a b).inv) = _
  rw [Category.id_comp, ← pointOrdinary_edge e, Equiv.symm_apply_apply]
  rw [← geometricHomOppositeIso_edge e, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    pointOrdinary_edge]

set_option backward.isDefEq.respectTransparency false in
private theorem reverseHomEquiv_comp {X : SSet.{u}} [X.Quasicategory] {a b c : X _⦋0⦌}
    (f : hobj a ⟶ hobj b) (g : hobj b ⟶ hobj c) :
    reverseHomEquiv a c (f ≫ g) = reverseHomEquiv b c g ≫ reverseHomEquiv a b f := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨d, rfl⟩ := exists_edge_of_homotopyCategory_hom g
  change Edge a b at e
  change Edge b c at d
  rw [HomotopyCategory.homMk_comp_homMk (e.compStruct d), reverseHomEquiv_homMk,
    reverseHomEquiv_homMk, reverseHomEquiv_homMk,
    HomotopyCategory.homMk_comp_homMk (opCompStruct (e.compStruct d))]

set_option backward.isDefEq.respectTransparency false in
private theorem reverseHomEquiv_map {X Y : SSet.{u}} [X.Quasicategory] (F : X ⟶ Y)
    {a b : X _⦋0⦌} (f : hobj a ⟶ hobj b) :
    reverseHomEquiv _ _ ((ho F).map f) = (ho (opFunctor.map F)).map (reverseHomEquiv a b f) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  change Edge a b at e
  change reverseHomEquiv (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b)
    ((ho F).map (homMk e)) = _
  rw [mapHomotopyCategory_map_homMk, reverseHomEquiv_homMk, reverseHomEquiv_homMk,
    mapHomotopyCategory_map_homMk]
  rfl

public abbrev counitEdge {X Y : SSet.{u}} {L : X ⟶ Y} {R : Y ⟶ X}
    (ε : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L)) (y : Y _⦋0⦌) :=
  Edge.ofSimplicialObjectHomotopy ε.opCounit.toSimplicialObjectHomotopy y

set_option backward.isDefEq.respectTransparency false in
private theorem op_counitEdge {X Y : SSet.{u}} {L : X ⟶ Y} {R : Y ⟶ X}
    (ε : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L)) (y : Y _⦋0⦌) :
    opEdge (counitEdge ε y) = ε.component (opObjEquiv.symm y) := by
  apply Edge.ext
  have h₁ := congrArg SSet.yonedaEquiv (ε.component_yoneda (opObjEquiv.symm y))
  have h₂ := congrArg SSet.yonedaEquiv (simplicialHomotopy_component_yoneda ε.opCounit y)
  rw [Equiv.apply_symm_apply] at h₁ h₂
  rw [opEdge_edge, counitEdge, h₂, h₁]
  let s : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let c := (SSet.const (opObjEquiv.symm y) : (Δ[1] : SSet.{u}) ⟶ Y.op).app (op ⦋1⦌) s
  change opObjEquiv.symm (opObjEquiv (ε.h.app (op ⦋1⦌)
    (c, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) s)))) = ε.h.app (op ⦋1⦌) (c, s)
  rw [Equiv.symm_apply_apply]
  apply congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ ε.h.app (op ⦋1⦌) (c, t))
  apply stdSimplex.ext
  intro j
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  exact Fin.rev_rev j

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 1200 in
set_option maxHeartbeats 800000 in
private theorem bijective_counit_hom {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X}
    (ε : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L))
    (hε : letI : Y.op.Quasicategory := quasicategory_op; ε.IsUnit)
    (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    Function.Bijective (fun f : hobj x ⟶ hobj (R.app (op ⦋0⦌) y) ↦
      (ho L).map f ≫ homMk (counitEdge ε y)) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  let v := (opObjEquiv.symm y : Y.op _⦋0⦌)
  let w := (opObjEquiv.symm x : X.op _⦋0⦌)
  let A := reverseHomEquiv x (R.app (op ⦋0⦌) y)
  let B := reverseHomEquiv (L.app (op ⦋0⦌) x) y
  let k := ordinaryUnitHomEquiv ε hε (hobj v) (hobj w)
  have h := B.symm.bijective.comp (k.bijective.comp A.bijective)
  have he : (fun f : hobj x ⟶ hobj (R.app (op ⦋0⦌) y) ↦
      (ho L).map f ≫ homMk (counitEdge ε y)) = B.symm ∘ k ∘ A := by
    funext f
    apply B.injective
    change reverseHomEquiv (L.app (op ⦋0⦌) x) y ((ho L).map f ≫ homMk (counitEdge ε y)) =
      B (B.symm (k (A f)))
    rw [Equiv.apply_symm_apply, reverseHomEquiv_comp, reverseHomEquiv_homMk, op_counitEdge]
    exact (congrArg (homMk (ε.component v) ≫ ·) (reverseHomEquiv_map L f)).trans
      (congrArg (· ≫ (ho (opFunctor.map L)).map (A f)) (ordinaryUnit_app ε v).symm)
  rw [he]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- If the comparison induces bijections on maps into the image of the right
adjoint, its specified counit composite is an equivalence. -/
public theorem isIso_of_counit_mate {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X}
    (ε : AdjunctionUnitTransformation (opFunctor.map R) (opFunctor.map L))
    (hε : letI : Y.op.Quasicategory := quasicategory_op; ε.IsUnit)
    {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (α : Edge x (R.app (op ⦋0⦌) y)) (m : Edge (L.app (op ⦋0⦌) x) y)
    (hm : (α.map L).CompStruct (counitEdge ε y) m)
    (hα : ∀ Q : Y _⦋0⦌, Function.Bijective (fun f : hobj y ⟶ hobj Q ↦
      homMk α ≫ (ho R).map f)) :
    IsIso (homMk m) := by
  apply isIso_of_coyoneda_map_bijective
  intro Q
  induction Q using HomotopyCategory.rec with
  | mk Q =>
    let C := fun g : hobj x ⟶ hobj (R.app (op ⦋0⦌) Q) ↦
      (ho L).map g ≫ homMk (counitEdge ε Q)
    have h := (bijective_counit_hom ε hε x Q).comp (hα Q)
    have hEq : C ∘ (fun f : hobj y ⟶ hobj Q ↦ homMk α ≫ (ho R).map f) =
        (fun f ↦ homMk m ≫ f) := by
      funext f
      obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
      change Edge y Q at e
      have hn := (HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.ofSimplicialObjectHomotopy ε.opCounit.toSimplicialObjectHomotopy e)).trans
        (HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.ofSimplicialObjectHomotopy' ε.opCounit.toSimplicialObjectHomotopy e)).symm
      change ((ho L).map (homMk α ≫ (ho R).map (homMk e))) ≫ homMk (counitEdge ε Q) =
        homMk m ≫ homMk e
      rw [Functor.map_comp, Category.assoc, mapHomotopyCategory_map_homMk,
        mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      rw [show e.map (𝟙 Y) = e from Edge.ext rfl] at hn
      change homMk ((e.map R).map L) ≫ homMk (counitEdge ε Q) =
        homMk (counitEdge ε y) ≫ homMk e at hn
      rw [hn, ← Category.assoc, HomotopyCategory.homMk_comp_homMk hm]
    exact hEq ▸ h

end
end HigherToposTheory
