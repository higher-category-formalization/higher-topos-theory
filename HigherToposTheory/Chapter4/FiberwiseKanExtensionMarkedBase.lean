module

import HigherToposTheory.Chapter3.MarkedAnodyneLeftBaseChange
import HigherToposTheory.Chapter3.MarkedAnodyneReplacement
import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter3.CartesianInnerAnodynePullbacks
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalPushouts
import LeanFormalizations.Quasicategories.PointUndercategoryInitial
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import HigherToposTheory.Chapter3.MarkedPullbackColimits
import HigherToposTheory.Chapter2.SimplicialFactorizations
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# Marked extension of a Cartesian fibration

A marked replacement of a Cartesian fibration over an inner anodyne base extension.
The unit is compared on the actual vertex fibers using the undercategory of the replaced vertex.
-/

section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

private abbrev P := (Δ[0] : SSet.{u})

private theorem absoluteEquivalences_of_isIso {A B : MarkedSSet.{u}} (f : A ⟶ B) [IsIso f] :
    absoluteCartesianEquivalences f :=
  isCartesianEquivalence_of_isIso (overPointFunctor.map f)

private theorem categoricalEquivalences_of_absolute_overPoint
    {X Y : SSet.{u}} {p : X ⟶ P} {q : Y ⟶ P}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : natural p hp ⟶ natural q hq) (hf : absoluteCartesianEquivalences f) :
    categoricalEquivalences f.hom := by
  let X' := MarkedSSetOver.mk (natural p hp) p
  let Y' := MarkedSSetOver.mk (natural q hq) q
  let j : X' ⟶ Y' := Over.homMk f (isTerminalSharpPoint.hom_ext _ _)
  let eX : overPointFunctor.obj (natural p hp) ≅ X' :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  let eY : overPointFunctor.obj (natural q hq) ≅ Y' :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  have hj : IsCartesianEquivalence j := by
    have h : j = eX.inv ≫ overPointFunctor.map f ≫ eY.hom := by
      apply Over.OverMorphism.ext
      change f = 𝟙 _ ≫ f ≫ 𝟙 _
      simp
    rw [h]
    exact (cartesianEquivalences P).comp_mem _ _ (isCartesianEquivalence_of_isIso _)
      ((cartesianEquivalences P).comp_mem _ _ hf (isCartesianEquivalence_of_isIso _))
  let w : f.hom ≫ q = p := congrArg Hom.hom (Over.w j)
  have hv0 := ((cartesianEquivalence_tfae hp hq j).out 1 3).1 hj
  have hv := (hv0 (𝟙 P)).categoricalEquivalences
  have hComm : baseChangeMap w (𝟙 P) ≫ pullback.fst q (𝟙 P) = pullback.fst p (𝟙 P) ≫ f.hom :=
    pullback.lift_fst _ _ _
  apply categoricalEquivalences.of_precomp (pullback.fst p (𝟙 P)) _ (categoricalEquivalences.of_isIso _)
  rw [← hComm]
  exact categoricalEquivalences.comp_mem _ _ hv (categoricalEquivalences.of_isIso _)

private theorem liftPoint_leftAnodyne {S T E : SSet.{u}} {i : S ⟶ T} {r : E ⟶ T}
    (hi : innerAnodyneExtensions i) (hr : leftFibrations r)
    {s : P ⟶ S} {e : P ⟶ E} (w : s ≫ i = e ≫ r) (he : leftAnodyneExtensions e) :
    leftAnodyneExtensions (pullback.lift s e w) := by
  let z := pullback.lift s e w
  have hSym : (pullbackSymmetry i r).hom ≫ pullback.fst r i = pullback.snd i r :=
    pullback.lift_fst _ _ _
  have hv : categoricalEquivalences (pullback.snd i r) :=
    hSym ▸ categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_pullback_innerAnodyne_leftFibration r hi hr)
  have hvOp : SimplicialMap.IsCategoricalEquivalence (SSet.opFunctor.map (pullback.snd i r)) :=
    .of_categoricalEquivalences _ ((categoricalEquivalences_op_iff _).2 hv)
  have hCof : IsCofinal (SSet.opFunctor.map z) := by
    apply (isCofinal_comp_iff_of_isCategoricalEquivalence (SSet.opFunctor.map z) hvOp).1
    rw [← SSet.opFunctor.map_comp, show z ≫ pullback.snd i r = e from pullback.lift_snd _ _ _]
    exact (isLeftCofinal_iff_isCofinal_opFunctor e).1 (isLeftCofinal_of_leftAnodyne he)
  let : Mono z := stdSimplex.isTerminalObj₀.mono_from _
  let : Mono (SSet.opFunctor.map z) := SSet.opEquivalence.functor.map_mono z
  exact (isLeftAnodyne_iff_leftAnodyneExtensions z).1
    ((isLeftAnodyne_iff_op_isRightAnodyne z).2
      ((isCofinal_iff_isRightAnodyne_of_mono _).1 hCof))

private def pullbackPointToTotal {X T E : MarkedSSet.{u}} (p : X ⟶ T) (r : E ⟶ T)
    (e : sharp.obj P ⟶ E) : pullback p (e ≫ r) ⟶ pullback p r :=
  pullback.lift (pullback.fst p (e ≫ r)) (pullback.snd p (e ≫ r) ≫ e)
    (by rw [Category.assoc, pullback.condition])

private theorem absoluteEquivalences_pullbackPointToTotal
    {X S T E : SSet.{u}} (p : X ⟶ S) (hp : IsCartesianFibration p)
    (i : S ⟶ T) [Mono i] (r : E ⟶ T) {s : P ⟶ S} {e : P ⟶ E}
    (w : s ≫ i = e ≫ r) (he : leftAnodyneExtensions (pullback.lift s e w)) :
    absoluteCartesianEquivalences
      (pullbackPointToTotal (naturalHom p hp ≫ sharp.map i) (sharp.map r) (sharp.map e)) := by
  let z := pullback.lift s e w
  let b := naturalHom p hp ≫ sharp.map i
  let re := sharp.map r
  let es := sharp.map e
  let u := pullback.fst b re
  let v := pullback.snd b re
  let c := pullback.fst b (es ≫ re)
  let d := pullback.snd b (es ≫ re)
  let m := pullbackPointToTotal b re es
  let hE := (IsPullback.of_hasPullback i r).map sharp
  have hEq : (u ≫ naturalHom p hp) ≫ sharp.map i = v ≫ re :=
    (Category.assoc _ _ _).trans pullback.condition
  let t : pullback b re ⟶ sharp.obj (pullback i r) := hE.lift (u ≫ naturalHom p hp) v hEq
  have ht₁ : t ≫ sharp.map (pullback.fst i r) = u ≫ naturalHom p hp := hE.lift_fst _ _ _
  have ht₂ : t ≫ sharp.map (pullback.snd i r) = v := hE.lift_snd _ _ _
  have hU : IsPullback u t (naturalHom p hp) (sharp.map (pullback.fst i r)) :=
    IsPullback.of_bot (ht₂.symm ▸ IsPullback.of_hasPullback b re) ht₁.symm hE
  have hS : IsPullback (sharp.map s) (𝟙 _) (sharp.map i) (es ≫ re) := by
    let hS₀ : IsPullback s (𝟙 _) i (e ≫ r) := IsPullback.of_vert_isIso_mono
      ⟨w.trans (Category.id_comp _).symm⟩
    have hS₁ := hS₀.map sharp
    have hm₀ : sharp.map (𝟙 P) = 𝟙 (sharp.obj P) := sharp.map_id P
    have hm₁ : sharp.map (e ≫ r) = es ≫ re := sharp.map_comp e r
    rw [hm₀, hm₁] at hS₁
    exact hS₁
  have hComm : c ≫ naturalHom p hp = d ≫ sharp.map s := by
    let : Mono (sharp.map i) := sharp.map_mono i
    apply (cancel_mono (sharp.map i)).1
    calc
      (c ≫ naturalHom p hp) ≫ sharp.map i = d ≫ es ≫ re :=
        (Category.assoc _ _ _).trans pullback.condition
      _ = (d ≫ sharp.map s) ≫ sharp.map i := by
        rw [Category.assoc]
        exact congrArg (d ≫ ·) ((Category.id_comp _).symm.trans hS.w.symm)
  have hPoint : IsPullback c d (naturalHom p hp) (sharp.map s) :=
    IsPullback.of_bot (by rw [Category.comp_id]; exact IsPullback.of_hasPullback b (es ≫ re)) hComm hS
  have hz₁ : sharp.map z ≫ sharp.map (pullback.fst i r) = sharp.map s := by
    rw [← sharp.map_comp, pullback.lift_fst]
  have hz₂ : sharp.map z ≫ sharp.map (pullback.snd i r) = es := by
    rw [← sharp.map_comp, pullback.lift_snd]
  have hm₁ : m ≫ u = c := pullback.lift_fst _ _ _
  have hm₂ : m ≫ v = d ≫ es := pullback.lift_snd _ _ _
  have hm : m ≫ t = d ≫ sharp.map z := by
    apply hE.hom_ext
    · rw [Category.assoc, ht₁, ← Category.assoc m u, hm₁, Category.assoc, hz₁, hComm]
    · rw [Category.assoc, ht₂, hm₂, Category.assoc, hz₂]
  have hCol : IsPullback m d t (sharp.map z) :=
    IsPullback.of_right (hm₁.symm ▸ hz₁.symm ▸ hPoint) hm hU
  exact absoluteEquivalences_of_pullback_sharp_leftAnodyne he
    (markedAnodyne.rlp.of_isPullback hU (rlp_markedAnodyne_naturalHom hp)) hCol.flip

end
end HigherToposTheory.MarkedSSet

end

section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.MarkedSSet
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

private abbrev Point := (Δ[0] : SSet.{u})

private abbrev markedPullbackMap {A B T E : MarkedSSet.{u}} (b : B ⟶ T) (j : A ⟶ B) (r : E ⟶ T) :=
  (baseChangeTotal r).map (Over.homMk j : Over.mk (j ≫ b) ⟶ Over.mk b)

@[reassoc] private theorem markedPullbackMap_fst {A B T E : MarkedSSet.{u}} (b : B ⟶ T)
    (j : A ⟶ B) (r : E ⟶ T) : markedPullbackMap b j r ≫ pullback.fst b r =
      pullback.fst (j ≫ b) r ≫ j := pullback.lift_fst _ _ _

@[reassoc] private theorem markedPullbackMap_snd {A B T E : MarkedSSet.{u}} (b : B ⟶ T)
    (j : A ⟶ B) (r : E ⟶ T) : markedPullbackMap b j r ≫ pullback.snd b r =
      pullback.snd (j ≫ b) r := pullback.lift_snd _ _ _

@[reassoc] private theorem pullbackPointToTotal_fst {X T E : MarkedSSet.{u}} (p : X ⟶ T) (r : E ⟶ T)
    (e : sharp.obj Point ⟶ E) : pullbackPointToTotal p r e ≫ pullback.fst p r =
      pullback.fst p (e ≫ r) := pullback.lift_fst _ _ _

@[reassoc] private theorem pullbackPointToTotal_snd {X T E : MarkedSSet.{u}} (p : X ⟶ T) (r : E ⟶ T)
    (e : sharp.obj Point ⟶ E) : pullbackPointToTotal p r e ≫ pullback.snd p r =
      pullback.snd p (e ≫ r) ≫ e := pullback.lift_snd _ _ _

private theorem absoluteEquivalences_markedVertexMap {A B : MarkedSSet.{u}} {T E : SSet.{u}}
    {j : A ⟶ B} (hj : markedAnodyne j) (b : B ⟶ sharp.obj T) {r : E ⟶ T}
    (hr : leftFibrations r) (e : Point ⟶ E)
    (ha : absoluteCartesianEquivalences (pullbackPointToTotal (j ≫ b) (sharp.map r) (sharp.map e)))
    (hb : absoluteCartesianEquivalences (pullbackPointToTotal b (sharp.map r) (sharp.map e))) :
    absoluteCartesianEquivalences (markedPullbackMap b j (sharp.map e ≫ sharp.map r)) := by
  have h : absoluteCartesianEquivalences (markedPullbackMap b j (sharp.map r)) :=
    (absoluteEquivalence_baseChangeTotal_sharp_leftFibration r hr hj b).1
  have sq :
      markedPullbackMap b j (sharp.map e ≫ sharp.map r) ≫ pullbackPointToTotal b (sharp.map r) (sharp.map e) =
      pullbackPointToTotal (j ≫ b) (sharp.map r) (sharp.map e) ≫ markedPullbackMap b j (sharp.map r) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullbackPointToTotal_fst, markedPullbackMap_fst,
        pullbackPointToTotal_fst_assoc]
    · simp only [Category.assoc, pullbackPointToTotal_snd, markedPullbackMap_snd]
      exact markedPullbackMap_snd_assoc b j (sharp.map e ≫ sharp.map r) (sharp.map e)
  apply absoluteCartesianEquivalences.of_postcomp _ _ hb
  rw [sq]
  exact absoluteCartesianEquivalences.comp_mem _ _ ha h

private theorem markedFiberPullback {X S T : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    {i : S ⟶ T} [Mono i] {s : Point ⟶ S} {v : Point ⟶ T} (w : s ≫ i = v) :
    IsPullback (naturalBaseChangeMap (IsPullback.of_hasPullback p s) hp)
      (naturalHom (pullback.snd p s)
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p s) hp))
      (naturalHom p hp ≫ sharp.map i) (sharp.map v) := by
  let hS : IsPullback s (𝟙 _) i v := IsPullback.of_vert_isIso_mono
    ⟨w.trans (Category.id_comp _).symm⟩
  have H := (isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback p s) hp).paste_vert
    (hS.map sharp)
  rw [sharp.map_id, Category.comp_id] at H
  exact H

private theorem categoricalEquivalences_vertexMap_of_markedAnodyne
    {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ T}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {i : S ⟶ T} (hi : innerAnodyneExtensions i)
    {j : natural p hp ⟶ natural q hq} (hj : markedAnodyne j)
    (h : j ≫ naturalHom q hq = naturalHom p hp ≫ sharp.map i)
    {s : Point ⟶ S} {E : SSet.{u}} {r : E ⟶ T} (hr : leftFibrations r)
    (e : Point ⟶ E) (he : leftAnodyneExtensions e) (w : s ≫ i = e ≫ r) :
    categoricalEquivalences (pullback.lift (pullback.fst p s ≫ j.hom) (pullback.snd p s)
      (show (pullback.fst p s ≫ j.hom) ≫ q = pullback.snd p s ≫ (e ≫ r) from by
        have hw := congrArg Hom.hom h
        change j.hom ≫ q = p ≫ i at hw
        rw [Category.assoc, hw, pullback.condition_assoc, w])) := by
  let : Mono i := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)
  let b := naturalHom q hq
  have heA := liftPoint_leftAnodyne hi hr w he
  have heB := liftPoint_leftAnodyne (innerAnodyneExtensions.id_mem T) hr (Category.comp_id (e ≫ r)) he
  have hColA := absoluteEquivalences_pullbackPointToTotal p hp i r w heA
  have hColB := absoluteEquivalences_pullbackPointToTotal q hq (𝟙 T) r (Category.comp_id (e ≫ r)) heB
  rw [← h] at hColA
  rw [sharp.map_id, Category.comp_id] at hColB
  have hV := absoluteEquivalences_markedVertexMap hj b hr e hColA hColB
  let pSp := pullback.snd p s
  let qSp := pullback.snd q (e ≫ r)
  let hpSp := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p s) hp
  let hqSp := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q (e ≫ r)) hq
  have hS : IsPullback (naturalBaseChangeMap (IsPullback.of_hasPullback p s) hp) (naturalHom pSp hpSp)
      (j ≫ b) (sharp.map e ≫ sharp.map r) := by
    rw [← sharp.map_comp, h]
    exact markedFiberPullback hp w
  have hT : IsPullback (naturalBaseChangeMap (IsPullback.of_hasPullback q (e ≫ r)) hq)
      (naturalHom qSp hqSp) b (sharp.map e ≫ sharp.map r) := by
    rw [← sharp.map_comp]
    exact isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback q (e ≫ r)) hq
  let m := hS.isoPullback.hom ≫ markedPullbackMap b j (sharp.map e ≫ sharp.map r) ≫ hT.isoPullback.inv
  have hm : absoluteCartesianEquivalences m := absoluteCartesianEquivalences.comp_mem _ _
    (absoluteEquivalences_of_isIso _) (absoluteCartesianEquivalences.comp_mem _ _ hV
      (absoluteEquivalences_of_isIso _))
  have hcat : categoricalEquivalences (m.hom : pullback p s ⟶ pullback q (e ≫ r)) :=
    categoricalEquivalences_of_absolute_overPoint hpSp hqSp m hm
  have eq : (m.hom : pullback p s ⟶ pullback q (e ≫ r)) =
      pullback.lift (pullback.fst p s ≫ j.hom) (pullback.snd p s) (by
        have hw := congrArg Hom.hom h
        change j.hom ≫ q = p ≫ i at hw
        rw [Category.assoc, hw, pullback.condition_assoc, w]) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      have hInv : hT.isoPullback.inv ≫ naturalBaseChangeMap (IsPullback.of_hasPullback q (e ≫ r)) hq =
          pullback.fst b (sharp.map e ≫ sharp.map r) := by
        exact (congrArg (hT.isoPullback.inv ≫ ·) hT.isoPullback_hom_fst.symm).trans
          (Iso.inv_hom_id_assoc _ _)
      have hMap : m ≫ naturalBaseChangeMap (IsPullback.of_hasPullback q (e ≫ r)) hq =
          naturalBaseChangeMap (IsPullback.of_hasPullback p s) hp ≫ j := by
        change (hS.isoPullback.hom ≫ markedPullbackMap b j (sharp.map e ≫ sharp.map r) ≫
          hT.isoPullback.inv) ≫ _ = _
        rw [Category.assoc, Category.assoc, hInv, markedPullbackMap_fst,
          hS.isoPullback_hom_fst_assoc]
      exact congrArg Hom.hom hMap
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact eq ▸ hcat

private theorem exists_leftAnodyne_undercategoryPoint {T : SSet.{u}} [T.Quasicategory]
    (v : Point ⟶ T) :
    ∃ e : Point ⟶ joinExtensions v, e ≫ joinExtensionsProjection v = v ∧
      leftAnodyneExtensions e := by
  let x := SSet.yonedaEquiv v
  have hx : SSet.const (X := Point) x = v := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← hx]
  exact ⟨SSet.const (pointUndercategoryIdentity x), pointUndercategoryIdentity_comp_projection x,
    (isInitial_pointUndercategoryIdentity x).leftAnodyneExtensions_point⟩

private theorem categoricalEquivalences_markedAnodyne_fiber
    {X Y S T : SSet.{u}} [T.Quasicategory] {p : X ⟶ S} {q : Y ⟶ T}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {i : S ⟶ T} (hi : innerAnodyneExtensions i)
    {j : natural p hp ⟶ natural q hq} (hj : markedAnodyne j)
    (h : j ≫ naturalHom q hq = naturalHom p hp ≫ sharp.map i)
    (s : Point ⟶ S) (w : j.hom ≫ q = p ≫ i) :
    categoricalEquivalences (pullback.lift (pullback.fst p s ≫ j.hom) (pullback.snd p s)
      (show (pullback.fst p s ≫ j.hom) ≫ q = pullback.snd p s ≫ (s ≫ i) from by
        rw [Category.assoc, w, pullback.condition_assoc])) := by
  let v := s ≫ i
  obtain ⟨e, hw, he⟩ := exists_leftAnodyne_undercategoryPoint v
  let r := joinExtensionsProjection v
  have hr : leftFibrations r := leftFibrations_joinExtensionsProjection v
  let liftAt (z : Point ⟶ T) (hz : z = v) : pullback p s ⟶ pullback q z :=
    pullback.lift (pullback.fst p s ≫ j.hom) (pullback.snd p s) (by
      rw [Category.assoc, w, pullback.condition_assoc, hz])
  have H : categoricalEquivalences (liftAt (e ≫ r) hw) :=
    categoricalEquivalences_vertexMap_of_markedAnodyne hp hq hi hj h hr e he hw.symm
  have transport (z : Point ⟶ T) (hz : z = v) (H : categoricalEquivalences (liftAt z hz)) :
      categoricalEquivalences (liftAt v rfl) := by
    subst z
    exact H
  exact transport (e ≫ r) hw H


end
end HigherToposTheory.MarkedSSet

end

section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.MarkedSSet
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000


private def strictVertexMap {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ T}
    {i : S ⟶ T} {j : X ⟶ Y} (w : j ≫ q = p ≫ i) (s : Point ⟶ S) :
    pullback p s ⟶ pullback q (s ≫ i) :=
  pullback.lift (pullback.fst p s ≫ j) (pullback.snd p s)
    (by rw [Category.assoc, w, pullback.condition_assoc])

private theorem totalEquivalence_of_strictVertexMaps
    {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ T}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {i : S ⟶ T} (hi : innerAnodyneExtensions i)
    (j : natural p hp ⟶ natural q hq) (w : j.hom ≫ q = p ≫ i)
    (hV : ∀ s : Point ⟶ S, categoricalEquivalences (strictVertexMap w s)) :
    categoricalEquivalences j.hom := by
  let r := pullback.snd q i
  let hR := IsPullback.of_hasPullback q i
  let g := pullback.lift j.hom p w
  have wg : g ≫ r = p := pullback.lift_snd _ _ _
  have hgf : g ≫ pullback.fst q i = j.hom := pullback.lift_fst _ _ _
  have hr := isCartesianFibration_of_isPullback hR hq
  have hg : ∀ e, IsCartesianEdge p e → IsCartesianEdge r (e ≫ g) := by
    intro e he
    apply (mem_natural_baseChange_iff hR hq (e ≫ g)).2
    rw [Category.assoc, hgf]
    exact j.map_mem he
  have hv (s : Point ⟶ S) : categoricalEquivalences (baseChangeMap wg s) := by
    let hF := (IsPullback.of_hasPullback r s).paste_horiz hR
    let f := baseChangeMap wg s
    have hf : f ≫ hF.isoPullback.hom = strictVertexMap w s := by
      apply pullback.hom_ext
      · rw [Category.assoc, hF.isoPullback_hom_fst, ← Category.assoc,
          baseChangeMap_fst, Category.assoc, hgf]
        exact (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, hF.isoPullback_hom_snd, baseChangeMap_snd]
        exact (pullback.lift_snd _ _ _).symm
    exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences.of_isIso _)
      (hf.symm ▸ hV s)
  have ht {p' : X ⟶ S} (w' : g ≫ r = p') (hp' : IsCartesianFibration p')
      (h' : ∀ e, IsCartesianEdge p' e → IsCartesianEdge r (e ≫ g))
      (hf' : ∀ s : Point ⟶ S, categoricalEquivalences (baseChangeMap w' s)) :
      categoricalEquivalences g := by
    subst p'
    exact (categoricalEquivalence_of_cartesianFibration_vertexFibers g r hp' hr h' fun z ↦
      SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (hf' (SSet.const z))).categoricalEquivalences
  rw [← hgf]
  exact categoricalEquivalences.comp_mem _ _ (ht wg hp hg hv)
    (categoricalEquivalences_pullback_innerAnodyne_cartesianFibration q hi hq)

private theorem exists_cartesianFibration_extension_along_innerAnodyne
    {X S T : SSet.{u}} [T.Quasicategory] (p : X ⟶ S) (hp : IsCartesianFibration p)
    (i : S ⟶ T) (hi : innerAnodyneExtensions i) :
    ∃ (Y : SSet.{u}) (q : Y ⟶ T) (j : X ⟶ Y) (w : j ≫ q = p ≫ i),
      IsCartesianFibration q ∧ categoricalEquivalences j ∧
        (∀ e, IsCartesianEdge p e → IsCartesianEdge q (e ≫ j)) ∧
        ∀ s : Point ⟶ S, categoricalEquivalences (strictVertexMap w s) := by
  let A : MarkedSSetOver T := Over.mk (naturalHom p hp ≫ sharp.map i)
  let B := (markedAnodyneReplacement T).obj A
  let Y := B.left.obj
  let q : Y ⟶ T := B.hom.hom
  obtain ⟨hq, hB⟩ : ∃ hq : IsCartesianFibration q, B.left = natural q hq :=
    markedAnodyneReplacement_exists_eq_natural A
  let u := ((markedAnodyneReplacementUnit T).app A).left
  let j : natural p hp ⟶ natural q hq := u ≫ eqToHom hB
  have hj : markedAnodyne j := markedAnodyne.comp_mem _ _
    (markedAnodyneReplacementUnit_markedAnodyne A) (markedAnodyne.of_isIso _)
  have hid : (eqToHom hB).hom = 𝟙 Y := by
    change forget.map (eqToHom hB) = _
    rw [eqToHom_map]
    rfl
  have w : j.hom ≫ q = p ≫ i := by
    change (u.hom ≫ (eqToHom hB).hom) ≫ q = _
    rw [hid, Category.comp_id]
    exact congrArg Hom.hom (Over.w ((markedAnodyneReplacementUnit T).app A))
  have hw : j ≫ naturalHom q hq = naturalHom p hp ≫ sharp.map i := hom_ext w
  have hV (s : Point ⟶ S) : categoricalEquivalences (strictVertexMap w s) :=
    categoricalEquivalences_markedAnodyne_fiber hp hq hi hj hw s w
  exact ⟨Y, q, j.hom, w, hq, totalEquivalence_of_strictVertexMaps hp hq hi j w hV,
    fun e he ↦ j.map_mem he, hV⟩


end
end HigherToposTheory.MarkedSSet

end

section

open CategoryTheory Limits MorphismProperty CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.MarkedSSet
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

private abbrev Interval := (Δ[1] : SSet.{u})

private def spatialSection {S : SSet.{u}} (s : Point ⟶ S) : Interval ⟶ S ⊗ Interval :=
  lift (stdSimplex.isTerminalObj₀.from Interval ≫ s) (𝟙 Interval)

private abbrev spatialFiber {X S : SSet.{u}} (r : X ⟶ S ⊗ Interval) (s : Point ⟶ S) :=
  pullback (r ≫ fst S Interval) s

private abbrev spatialFiberIn {X S : SSet.{u}} (r : X ⟶ S ⊗ Interval) (s : Point ⟶ S) :=
  pullback.fst (r ≫ fst S Interval) s

private abbrev spatialFiberTime {X S : SSet.{u}} (r : X ⟶ S ⊗ Interval) (s : Point ⟶ S) :=
  spatialFiberIn r s ≫ r ≫ snd S Interval

private theorem isPullback_spatialFiber {X S : SSet.{u}} (r : X ⟶ S ⊗ Interval) (s : Point ⟶ S) :
    IsPullback (spatialFiberIn r s) (spatialFiberTime r s) r (spatialSection s) := by
  let t : IsTerminal (Point : SSet.{u}) := stdSimplex.isTerminalObj₀
  have hProd : IsPullback (snd S Interval) (fst S Interval) (t.from Interval) (t.from S) :=
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct S Interval) t).flip
  have hS : IsPullback (spatialSection s) (t.from Interval) (fst S Interval) s := by
    refine IsPullback.of_right ?_ ?_ hProd
    · rw [spatialSection, lift_snd, t.hom_ext (s ≫ t.from S) (𝟙 Point)]
      exact IsPullback.id_horiz (t.from Interval)
    · simp [spatialSection, t]
  have hO : IsPullback (spatialFiberIn r s) (spatialFiberTime r s ≫ t.from Interval)
      (r ≫ fst S Interval) s := by
    rw [t.hom_ext (spatialFiberTime r s ≫ t.from Interval) (pullback.snd (r ≫ fst S Interval) s)]
    exact IsPullback.of_hasPullback _ _
  refine hO.of_bot ?_ hS
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [spatialSection, Category.assoc, lift_fst] using hO.w
  · simp [spatialSection]

private theorem spatialSection_natural {S T : SSet.{u}} (i : S ⟶ T) (s : Point ⟶ S) :
    spatialSection s ≫ (i ▷ Interval) = spatialSection (s ≫ i) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [spatialSection, Category.assoc]
  · simp [spatialSection]

variable {X Y S T : SSet.{u}} {r : X ⟶ S ⊗ Interval} {q : Y ⟶ T ⊗ Interval}
  {i : S ⟶ T} {j : X ⟶ Y} (w : j ≫ q = r ≫ (i ▷ Interval))

include w in
private theorem spatialMap : j ≫ q ≫ fst T Interval = (r ≫ fst S Interval) ≫ i := by
  rw [← Category.assoc, w, Category.assoc, whiskerRight_fst, Category.assoc]

private def spatialFiberMap (s : Point ⟶ S) : spatialFiber r s ⟶ spatialFiber q (s ≫ i) :=
  pullback.lift (spatialFiberIn r s ≫ j) (pullback.snd _ _)
    (by rw [Category.assoc, spatialMap w, ← Category.assoc, pullback.condition, Category.assoc])

@[reassoc] private theorem spatialFiberMap_fst (s : Point ⟶ S) :
    spatialFiberMap w s ≫ spatialFiberIn q (s ≫ i) = spatialFiberIn r s ≫ j :=
  pullback.lift_fst _ _ _

private theorem spatialFiberMap_time (s : Point ⟶ S) :
    spatialFiberMap w s ≫ spatialFiberTime q (s ≫ i) = spatialFiberTime r s := by
  rw [spatialFiberMap_fst_assoc, reassoc_of% w, whiskerRight_snd]

private theorem categoricalEquivalences_spatialFiberMap
    (hr : IsCartesianFibration r) (hq : IsCartesianFibration q)
    (hCart : ∀ e, IsCartesianEdge r e → IsCartesianEdge q (e ≫ j))
    (hV : ∀ t : Point ⟶ S ⊗ Interval, categoricalEquivalences (strictVertexMap w t))
    (s : Point ⟶ S) : categoricalEquivalences (spatialFiberMap w s) := by
  let rS := spatialFiberTime r s
  let qS := spatialFiberTime q (s ≫ i)
  let f := spatialFiberMap w s
  have hF : f ≫ qS = rS := spatialFiberMap_time w s
  let hR := isPullback_spatialFiber r s
  let hQ := isPullback_spatialFiber q (s ≫ i)
  have hrS := isCartesianFibration_of_isPullback hR hr
  have hqS := isCartesianFibration_of_isPullback hQ hq
  have hCartS (e : Interval ⟶ spatialFiber r s) (he : IsCartesianEdge rS e) :
      IsCartesianEdge qS (e ≫ f) := by
    apply (mem_natural_baseChange_iff hQ hq (e ≫ f)).2
    have h := (mem_natural_baseChange_iff hR hr e).1 he
    rw [Category.assoc, spatialFiberMap_fst]
    exact hCart _ h
  have hStrict (t : Point ⟶ Interval) : categoricalEquivalences (baseChangeMap hF t) := by
    let hrt := (IsPullback.of_hasPullback rS t).paste_horiz hR
    have hqt : IsPullback (pullback.fst qS t ≫ spatialFiberIn q (s ≫ i))
        (pullback.snd qS t) q ((t ≫ spatialSection s) ≫ (i ▷ Interval)) := by
      rw [Category.assoc, spatialSection_natural]
      exact (IsPullback.of_hasPullback qS t).paste_horiz hQ
    have hComm : baseChangeMap hF t ≫ hqt.isoPullback.hom =
        hrt.isoPullback.hom ≫ strictVertexMap w (t ≫ spatialSection s) := by
      apply pullback.hom_ext
      · rw [Category.assoc, hqt.isoPullback_hom_fst, ← Category.assoc, baseChangeMap_fst,
          Category.assoc, spatialFiberMap_fst]
        change _ = hrt.isoPullback.hom ≫ pullback.lift _ _ _ ≫ pullback.fst _ _
        rw [pullback.lift_fst, hrt.isoPullback_hom_fst_assoc, Category.assoc]
      · rw [Category.assoc, hqt.isoPullback_hom_snd, baseChangeMap_snd]
        change _ = hrt.isoPullback.hom ≫ pullback.lift _ _ _ ≫ pullback.snd _ _
        rw [pullback.lift_snd, hrt.isoPullback_hom_snd]
    apply categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences.of_isIso hqt.isoPullback.hom)
    rw [hComm]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (hV (t ≫ spatialSection s))
  have finish {p : spatialFiber r s ⟶ Interval} (h : f ≫ qS = p) (hp : IsCartesianFibration p)
      (hc : ∀ e, IsCartesianEdge p e → IsCartesianEdge qS (e ≫ f))
      (hv : ∀ t : Point ⟶ Interval, categoricalEquivalences (baseChangeMap h t)) :
      categoricalEquivalences f := by
    subst p
    exact (categoricalEquivalence_of_cartesianFibration_vertexFibers f qS hp hqS hc fun t ↦
      SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (hv (SSet.const t))).categoricalEquivalences
  exact finish hF hrS hCartS hStrict

end
end HigherToposTheory.MarkedSSet

end
