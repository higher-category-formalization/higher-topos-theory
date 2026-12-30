module

import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProjection
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.FatOvercategory

/-!
The relative slice in HTT 6.3.5.13 (b″), pp. 625–626.
Here `b` is the map induced by the shift transformation and `β` is the chosen
section of its pullback. The shift follows Keima Akasaka (@Yonoha),
Hub #4060, comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.ShiftSlice

open ParametrizedFatUndercategory

noncomputable section

universe u

variable {I Z : SSet.{u}} (q : Z ⟶ I) (b : I ⊗ Δ[1] ⟶ I)
  (β : Over.mk (𝟙 (I ⊗ Δ[1])) ⟶ Over.mk (pullback.snd q b))

private def dualSection :
    Over.mk (𝟙 (I ⊗ Δ[1]).op) ⟶ Over.mk (opFunctor.map (pullback.snd q b)) :=
  Over.homMk (opFunctor.map β.left) (by
    change opFunctor.map β.left ≫ opFunctor.map (pullback.snd q b) = 𝟙 _
    rw [← Functor.map_comp, show β.left ≫ pullback.snd q b = 𝟙 _ from Over.w β,
      opFunctor.map_id])

private abbrev total := (obj (dualSection q b β)).left.op

private def forget : total q b β ⟶ pullback q b :=
  opFunctor.map (projection (dualSection q b β)).left ≫
    (opFunctorCompOpFunctorIso.app (pullback q b)).hom

private def proj : total q b β ⟶ I ⊗ Δ[1] :=
  opFunctor.map (obj (dualSection q b β)).hom ≫
    (opFunctorCompOpFunctorIso.app (I ⊗ Δ[1])).hom

private theorem forget_proj : forget q b β ≫ pullback.snd q b = proj q b β := by
  unfold forget proj
  have nat : opFunctor.map (opFunctor.map (pullback.snd q b)) ≫
      (opFunctorCompOpFunctorIso.app _).hom =
      (opFunctorCompOpFunctorIso.app (pullback q b)).hom ≫ pullback.snd q b :=
    opFunctorCompOpFunctorIso.hom.naturality _
  rw [Category.assoc, ← nat,
    ← Category.assoc]
  have w : (projection (dualSection q b β)).left ≫ opFunctor.map (pullback.snd q b) =
      (obj (dualSection q b β)).hom := Over.w _
  rw [← Functor.map_comp, w]

private theorem forget_leg :
    forget q b β ≫ pullback.fst q b ≫ q = proj q b β ≫ b := by
  rw [pullback.condition, ← Category.assoc, forget_proj]

private theorem cocartesian (hq : IsCocartesianFibration q) :
    IsCocartesianFibration (proj q b β) := by
  have h := isCartesianFibration_structureMap (K := Over.mk (𝟙 (I ⊗ Δ[1]).op))
    (X := Over.mk (opFunctor.map (pullback.snd q b)))
    (isCartesianFibration_of_isIso (opFunctor.map (𝟙 (I ⊗ Δ[1]).op)))
    (dualSection q b β) (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q b) hq)
  let r := (obj (dualSection q b β)).hom
  change IsCartesianFibration (opFunctor.map (proj q b β))
  rw [proj, Functor.map_comp]
  have pb : IsPullback (opFunctorCompOpFunctorIso.app _).hom
      (opFunctor.map (opFunctor.map r)) r (opFunctorCompOpFunctorIso.app _).hom :=
    IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality r).symm⟩
  exact isCartesianFibration_comp (isCartesianFibration_of_isPullback pb h)
    (isCartesianFibration_of_isIso _)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : SSet.{u}} (t : Δ[0] ⟶ I ⊗ Δ[1]) (a : F ⟶ pullback q b)
  (d : F ⟶ Δ[0]) (x : Δ[0] ⟶ F)

/-- At a point of the cylinder, use the given model of the fiber and the
actual value of the section. Both legs of the comparison are prescribed. -/
private theorem dualFiber (pb : IsPullback a d (pullback.snd q b) t)
    (hx : x ≫ a = t ≫ β.left) :
    ∃ j : (fatOvercategory x).op ⟶ (obj (dualSection q b β)).left,
      IsPullback j (opFunctor.map (fatOvercategoryProjection x ≫ d))
        (obj (dualSection q b β)).hom (opFunctor.map t) ∧
      j ≫ (projection (dualSection q b β)).left =
        opFunctor.map (fatOvercategoryProjection x ≫ a) := by
  let p := dualSection q b β
  let g := opFunctor.map t
  let R := Over.pullback g
  let ht := stdSimplex.isTerminalObj₀.{u}.isTerminalObj opFunctor
  have src : IsPullback g (𝟙 _) (𝟙 _) g :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  let i : (Δ[0] : SSet.{u}).op ≅ (R.obj (Over.mk (𝟙 (I ⊗ Δ[1]).op))).left :=
    src.isoPullback
  have tgt := SSet.opEquivalence.{u}.functor.map_isPullback pb
  let e : F.op ≅ (R.obj (Over.mk (opFunctor.map (pullback.snd q b)))).left :=
    tgt.isoPullback
  have w : i.hom ≫ (R.map p).left = opFunctor.map x ≫ e.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      change i.hom ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ =
        opFunctor.map x ≫ tgt.isoPullback.hom ≫ pullback.fst _ _
      rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst]
      change src.isoPullback.hom ≫ pullback.fst _ _ ≫ _ = _
      rw [IsPullback.isoPullback_hom_fst_assoc]
      change opFunctor.map t ≫ opFunctor.map β.left = opFunctor.map x ≫ opFunctor.map a
      rw [← opFunctor.map_comp, ← opFunctor.map_comp, hx]
    · exact ht.hom_ext _ _
  let c := (Over.forget _).mapIso (baseChangeIso g p) ≪≫
    terminalIso ht (R.map p) ≪≫
    fatUndercategoryIsoOfDiagramIso (R.map p).left i e.symm
      (r := opFunctor.map x) (by rw [← Category.assoc, w]; simp) ≪≫
    (fatOvercategoryOpIso x).symm
  have hc : c.hom ≫ opFunctor.map (fatOvercategoryProjection x) =
      (R.map (projection p)).left ≫ e.inv := by
    simp only [c, Iso.trans_hom, Iso.symm_hom, ← fatOvercategoryOpIso_projection,
      Iso.inv_hom_id_assoc, Category.assoc, fatUndercategoryIsoOfDiagramIso,
      fatUndercategoryChange_projection, terminalIso_projection_assoc]
    rw [← Category.assoc]
    exact congrArg (· ≫ e.inv) (congrArg (·.left) (baseChangeIso_projection g p))
  refine ⟨c.inv ≫ pullback.fst (obj p).hom g, ?_, ?_⟩
  · exact (IsPullback.of_hasPullback (obj p).hom g).of_iso c (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (ht.hom_ext _ _) (by simp [p]) (by simp [g])
  · rw [opFunctor.map_comp, Category.assoc]
    apply (cancel_epi c.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, hc, Category.assoc]
    have he : e.inv ≫ opFunctor.map a = pullback.fst (opFunctor.map (pullback.snd q b)) g :=
      tgt.isoPullback_inv_fst
    rw [he]
    exact (pullback.lift_fst _ _ _).symm

private theorem sliceFiber (pb : IsPullback a d (pullback.snd q b) t)
    (hx : x ≫ a = t ≫ β.left) :
    ∃ j : fatOvercategory x ⟶ total q b β,
      IsPullback j (fatOvercategoryProjection x ≫ d) (proj q b β) t ∧
      j ≫ forget q b β = fatOvercategoryProjection x ≫ a := by
  obtain ⟨j, hj, hleg⟩ := dualFiber q b β t a d x pb hx
  let e := opFunctorCompOpFunctorIso
  refine ⟨(e.app (fatOvercategory x)).inv ≫ opFunctor.map j, ?_, ?_⟩
  · exact (SSet.opEquivalence.{u}.functor.map_isPullback hj).of_iso
      (e.app (fatOvercategory x)) (Iso.refl _) (e.app Δ[0]) (e.app (I ⊗ Δ[1]))
      (by simp; rfl) (e.hom.naturality (fatOvercategoryProjection x ≫ d))
      (by rw [Iso.refl_hom, Category.id_comp]; rfl) (e.hom.naturality t)
  · apply (cancel_epi (e.app (fatOvercategory x)).hom).1
    rw [← Category.assoc, Iso.hom_inv_id_assoc, forget, ← Category.assoc,
      ← opFunctor.map_comp, hleg]
    exact e.hom.naturality (fatOvercategoryProjection x ≫ a)

private theorem finalForget [F.Quasicategory] {y : F _⦋0⦌}
    (hy : LeanFormalizations.Quasicategories.IsFinal F y) :
    categoricalEquivalences (fatOvercategoryProjection (SSet.const y : Δ[0] ⟶ F)) := by
  apply categoricalEquivalences.of_precomp _ _ (categoricalEquivalences_fatOvercategoryComparison _)
  rw [fatOvercategoryComparison_projection]
  have h := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection y).1 hy
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ h)

variable (T : I ⟶ I) (hb : SSet.ι₀ ≫ b = T)

private abbrev zeroFace := pullback (proj q b β) SSet.ι₀

include hb in
private def zeroForget : zeroFace q b β ⟶ pullback q T :=
  pullback.lift (pullback.fst (proj q b β) SSet.ι₀ ≫ forget q b β ≫ pullback.fst q b)
    (pullback.snd (proj q b β) SSet.ι₀) (by
      rw [Category.assoc, Category.assoc, forget_leg, ← Category.assoc,
        pullback.condition, Category.assoc, hb])

include hb in
/-- The restriction of χ₀ at i is the slice of Z over the final object
at T(i). Its equivalence with the shifted fiber is exactly the map induced
by forgetting the cone, over the given leg into Z. -/
private theorem zeroFiber (hq : IsCocartesianFibration q) (i : Δ[0] ⟶ I)
    (y : (pullback q (i ≫ T)) _⦋0⦌)
    (hy : LeanFormalizations.Quasicategories.IsFinal _ y)
    (hβ : (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q (i ≫ T) =
      i ≫ SSet.ι₀ ≫ β.left ≫ pullback.fst q b) :
    let p := fatOvercategoryProjection (SSet.const y : Δ[0] ⟶ _)
    ∃ k : fatOvercategory (SSet.const y : Δ[0] ⟶ _) ⟶ zeroFace q b β,
      IsPullback k (p ≫ pullback.snd q (i ≫ T)) (pullback.snd (proj q b β) SSet.ι₀) i ∧
      categoricalEquivalences p ∧
      k ≫ zeroForget q b β T hb ≫ pullback.fst q T = p ≫ pullback.fst q (i ≫ T) := by
  let s := i ≫ SSet.ι₀
  let d := pullback.snd q (i ≫ T)
  let a := pullback.lift (pullback.fst q (i ≫ T)) (d ≫ s)
    (f := q) (g := b) (by rw [pullback.condition, Category.assoc, show s ≫ b = i ≫ T by
                            rw [show s = i ≫ SSet.ι₀ from rfl, Category.assoc, hb]])
  have pb : IsPullback a d (pullback.snd q b) s := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q b)
    rw [show a ≫ pullback.fst q b = pullback.fst q (i ≫ T) from pullback.lift_fst _ _ _,
      show s ≫ b = i ≫ T by unfold s; rw [Category.assoc, hb]]
    exact IsPullback.of_hasPullback _ _
  have hx : (SSet.const y : Δ[0] ⟶ _) ≫ a = s ≫ β.left := by
    apply pullback.hom_ext
    · unfold a s
      rw [Category.assoc, pullback.lift_fst, hβ, Category.assoc, Category.assoc]
    · rw [Category.assoc, pb.w, Category.assoc, show β.left ≫ pullback.snd q b = 𝟙 _ from Over.w β,
        ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (SSet.const y ≫ d) (𝟙 _),
        Category.id_comp]
      exact (Category.comp_id s).symm
  obtain ⟨j, hj, hw⟩ := sliceFiber q b β s a d _ pb hx
  intro p
  let k := pullback.lift j (p ≫ d ≫ i) (f := proj q b β) (g := SSet.ι₀)
    (by rw [hj.w, Category.assoc, Category.assoc, Category.assoc])
  refine ⟨k, ?_, ?_, ?_⟩
  · refine IsPullback.of_right ?_ (by unfold k; rw [pullback.lift_snd, Category.assoc])
      (IsPullback.of_hasPullback _ _)
    unfold k
    rw [pullback.lift_fst]
    exact hj
  · let : InnerFibration q := (innerFibration_iff _).2
      (((isCocartesianFibration_iff_shared q).1 hq).1)
    let : (pullback q (i ≫ T)).Quasicategory := quasicategory_of_innerFibration d
    exact finalForget hy
  · unfold zeroForget k
    rw [pullback.lift_fst, ← Category.assoc, pullback.lift_fst, ← Category.assoc, hw,
      Category.assoc, show a ≫ pullback.fst q b = _ from pullback.lift_fst _ _ _]

private abbrev zeroProjection := pullback.snd (proj q b β) SSet.ι₀

include hb in
private theorem zeroForget_over :
    zeroForget q b β T hb ≫ pullback.snd q T = zeroProjection q b β :=
  pullback.lift_snd _ _ _

include hb in
/-- The map on the chosen strict fibers induced by the zero-face projection. -/
private def zeroForgetAt (i : Δ[0] ⟶ I) :
    pullback (zeroProjection q b β) i ⟶ pullback q (i ≫ T) :=
  pullback.lift
    (pullback.fst (zeroProjection q b β) i ≫ zeroForget q b β T hb ≫ pullback.fst q T)
    (pullback.snd (zeroProjection q b β) i) (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (zeroForget q b β T hb),
        zeroForget_over, ← Category.assoc, pullback.condition, Category.assoc])

include hb in
private theorem zeroForgetAt_equivalence (hq : IsCocartesianFibration q) (i : Δ[0] ⟶ I)
    (y : (pullback q (i ≫ T)) _⦋0⦌)
    (hy : LeanFormalizations.Quasicategories.IsFinal _ y)
    (hβ : (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q (i ≫ T) =
      i ≫ SSet.ι₀ ≫ β.left ≫ pullback.fst q b) :
    categoricalEquivalences (zeroForgetAt q b β T hb i) := by
  obtain ⟨k, hk, hp, hw⟩ := zeroFiber q b β T hb hq i y hy hβ
  have eq : hk.isoPullback.hom ≫ zeroForgetAt q b β T hb i =
      fatOvercategoryProjection (SSet.const y : Δ[0] ⟶ _) := by
    apply pullback.hom_ext
    · unfold zeroForgetAt zeroProjection
      rw [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc, hw]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso
    hk.isoPullback.hom) (eq.symm ▸ hp : categoricalEquivalences
      (hk.isoPullback.hom ≫ zeroForgetAt q b β T hb i))

end
end HigherToposTheory.ShiftSlice
