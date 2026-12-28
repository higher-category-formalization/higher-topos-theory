module

import HigherToposTheory.Chapter4.RelativeFatJoinLeftExtensionCylinder

/-! The pair projection used by the relative cylinder base change is
available through an ordinary import. -/

open CategoryTheory Limits SSet
open HigherToposTheory.RelativeFatJoin

universe u

set_option backward.isDefEq.respectTransparency false in
example {J S B : SSet.{u}} (q : J ⟶ S) (v : B ⟶ S) :
    let K := Over.mk q
    let Z := Over.mk (𝟙 S)
    let U := Over.pullback v
    let e : Over.mk (𝟙 B) ⟶ U.obj Z :=
      Over.homMk (pullback.lift v (𝟙 B) (by simp [Z])) (pullback.lift_snd _ _ _)
    pairsMapRight (U.obj K) (Over.mk (𝟙 B)) e ≫ (pairsBaseChangeIso K Z v).hom ≫
        pullback.fst (pairsOver K Z).hom v =
      (pairsRightIdentityIso (pullback.snd q v)).hom ≫ pullback.fst q v ≫
        (pairsRightIdentityIso q).inv := by
  intro K Z U e
  apply (cancel_mono (pairsRightIdentityIso q).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [pairsRightIdentityIso_hom q, pairsBaseChangeIso_fst_first, ← Category.assoc,
    pairsMapRight_first, pairsRightIdentityIso_hom]
  rfl
