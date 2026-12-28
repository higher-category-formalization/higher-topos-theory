module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedPointedCone
import all HigherToposTheory.Chapter6.BifibrantSliceNerve

/-! The leg of the lifted compact-test cone before evaluation is
the universe lift of the exact original pointed leg. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev Jn := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
private abbrev joinStd := LeanFormalizations.Quasicategories.simplicialJoinStdIso

private theorem liftJoinPointIso :
    (uliftJoinStdIso.{u,u+1} (Δ[0] : SSet.{u}) ⦋0⦌).hom ≫
      Jn.{u+1}.map ((uliftStdIso.{u,u+1} ⦋0⦌).hom ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫
      (joinStd.{u+1} 0 0).hom =
    U.{u}.map (joinStd.{u} 0 0).hom ≫ (uliftStdIso.{u,u+1} ⦋1⦌).hom := by
  let a := uliftJoinStdIso.{u,u+1} (Δ[0] : SSet.{u}) ⦋0⦌ ≪≫
    Jn.{u+1}.mapIso (Iso.prod (uliftStdIso.{u,u+1} ⦋0⦌) (Iso.refl (Δ[0] : SSet.{u+1}))) ≪≫ joinStd.{u+1} 0 0
  let b := U.{u}.mapIso (joinStd.{u} 0 0) ≪≫ uliftStdIso.{u,u+1} ⦋1⦌
  have h : (a.symm ≪≫ b).hom = 𝟙 (Δ[1] : SSet.{u+1}) :=
    BifibrantSliceNerve.stdSimplex_iso_unique _
  change a.hom = b.hom
  exact ((Category.comp_id _).symm.trans (congrArg (a.hom ≫ ·) h.symm)).trans
    (Iso.hom_inv_id_assoc _ _)

private theorem liftJoinPointIso_inv :
    (joinStd.{u+1} 0 0).inv ≫ Jn.{u+1}.map ((uliftStdIso.{u,u+1} ⦋0⦌).inv ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫
      (uliftJoinStdIso.{u,u+1} (Δ[0] : SSet.{u}) ⦋0⦌).inv =
    (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.{u}.map (joinStd.{u} 0 0).inv := by
  let a := uliftJoinStdIso.{u,u+1} (Δ[0] : SSet.{u}) ⦋0⦌ ≪≫
    Jn.{u+1}.mapIso (Iso.prod (uliftStdIso.{u,u+1} ⦋0⦌) (Iso.refl (Δ[0] : SSet.{u+1}))) ≪≫ joinStd.{u+1} 0 0
  let b := U.{u}.mapIso (joinStd.{u} 0 0) ≪≫ uliftStdIso.{u,u+1} ⦋1⦌
  have h : a = b := by
    apply Iso.ext
    exact liftJoinPointIso
  change a.inv = b.inv
  exact congrArg Iso.inv h

private theorem liftJoinStd_point_naturality {D : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ D) :
    U.{u}.map (Jn.{u}.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ (uliftJoinStdIso.{u,u+1} D ⦋0⦌).hom =
      (uliftJoinStdIso.{u,u+1} (Δ[0] : SSet.{u}) ⦋0⦌).hom ≫
        Jn.{u+1}.map (U.{u}.map f ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) := by
  simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, uliftJoinIso_naturality, Category.assoc, Category.assoc,
    ← Jn.{u+1}.map_comp, ← Jn.{u+1}.map_comp, prod_comp, prod_comp]
  let j := (uliftStdIso.{u,u+1} ⦋0⦌).hom
  have h : (U.{u}.map f ≫ 𝟙 _ ×ₘ U.{u}.map (𝟙 (Δ[0] : SSet.{u})) ≫ j) =
      (𝟙 _ ≫ U.{u}.map f ×ₘ j ≫ 𝟙 _) :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((congrArg (· ≫ j) (U.{u}.map_id _)).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact congrArg (fun h => (uliftJoinIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).hom ≫ Jn.{u+1}.map h) h

private theorem liftJoinPointMap {D : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ D) :
    (joinStd.{u+1} 0 0).inv ≫
      Jn.{u+1}.map (((uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ U.{u}.map f) ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫
      (uliftJoinStdIso.{u,u+1} D ⦋0⦌).inv =
    (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.{u}.map
      ((joinStd.{u} 0 0).inv ≫ Jn.{u}.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
  let e := uliftStdIso.{u,u+1} ⦋0⦌
  let E := uliftJoinStdIso.{u,u+1} D ⦋0⦌
  let F := uliftJoinStdIso.{u,u+1} (Δ[0] : SSet.{u}) ⦋0⦌
  let m := Jn.{u}.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let n := Jn.{u+1}.map (U.{u}.map f ×ₘ 𝟙 (Δ[0] : SSet.{u+1}))
  have h : n ≫ E.inv = F.inv ≫ U.{u}.map m := by
    apply (cancel_mono E.hom).1
    have hn : U.{u}.map m ≫ E.hom = F.hom ≫ n := liftJoinStd_point_naturality f
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hn, Iso.inv_hom_id_assoc]
  have hp : Jn.{u+1}.map ((e.inv ≫ U.{u}.map f) ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) =
      Jn.{u+1}.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫ n := by
    rw [← Jn.{u+1}.map_comp, prod_comp, Category.id_comp]
  rw [hp, Category.assoc _ n, h]
  let p := (joinStd.{u+1} 0 0).inv
  let q := Jn.{u+1}.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u+1}))
  have hL : p ≫ q ≫ F.inv = (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.{u}.map (joinStd.{u} 0 0).inv :=
    liftJoinPointIso_inv
  change p ≫ q ≫ F.inv ≫ U.{u}.map m = _
  calc
    _ = (p ≫ q ≫ F.inv) ≫ U.{u}.map m := by simp only [Category.assoc]
    _ = _ := (congrArg (· ≫ U.{u}.map m) hL).trans (by rw [Category.assoc, ← U.{u}.map_comp])

/-- The actual cone leg at the lifted mark is precisely the lift of
its original pointed edge simplex. -/
theorem liftPointedRightCone_leg_edge {D P : SSet.{u}} (c : simplicialRightCone D ⟶ P) (j : D _⦋0⦌) :
    (colimitConeLeg (liftPointedRightCone.{u} c) (ULift.up j)).edge =
      ULift.up (colimitConeLeg c j).edge := by
  let f := SSet.const (X := (Δ[0] : SSet.{u})) j
  have h : (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ U.{u}.map f = SSet.const (X := (Δ[0] : SSet.{u+1})) (ULift.up j) := by
    apply SSet.yonedaEquiv.injective
    change ULift.up.{u+1} (SSet.yonedaEquiv f) =
      SSet.yonedaEquiv (X := U.{u}.obj D) (SSet.const (ULift.up j))
    exact (congrArg ULift.up (SSet.yonedaEquiv_const j)).trans (SSet.yonedaEquiv_const (X := U.{u}.obj D) (ULift.up j)).symm
  have hr := congrArg (· ≫ U.{u}.map c) (liftJoinPointMap f)
  rw [h, Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp] at hr
  rw [colimitConeLeg_edge, colimitConeLeg_edge]
  change SSet.yonedaEquiv _ = _
  exact congrArg SSet.yonedaEquiv hr

end
end HigherToposTheory.HoyoisEquivalenceRecognition
