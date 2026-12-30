module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import all HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter4.GeometricUniverseLift
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Universe lifts of adjunctions

[HTT §1.2.15, pp. 50–51](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=68) allows the
ambient universe to be enlarged. We show that the simplicial universe lift
`SSet.uliftFunctor.{w, v}` carries an adjunction of ∞-categories
([HTT Definition 5.2.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=355), printed
p. 337) to an adjunction, for arbitrary universes `v` and `w`.

## Main results

- `IsQuasicategoryLeftAdjoint.uliftFunctor_map`: if `F ⊣ G`, then the lifts satisfy
  `U F ⊣ U G`, where `U = SSet.uliftFunctor.{w, v}`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (fullyFaithfulSSetULift quasicategory_ulift_iff uliftHornIso uliftHornIso_ι uliftStdIso)
open scoped Simplicial

universe v w

namespace HigherToposTheory

noncomputable section

/-- The lift of `K ⊗ Δ¹` is the product of the lift of `K` with `Δ¹`. -/
private def uliftCylinderIso (K : SSet.{v}) :
    (SSet.uliftFunctor.{w, v}).obj K ⊗ (Δ[1] : SSet.{max v w}) ≅
      (SSet.uliftFunctor.{w, v}).obj (K ⊗ (Δ[1] : SSet.{v})) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (x.1.down, ULift.up x.2.down)
      invFun := fun x ↦ (ULift.up x.down.1, ULift.up x.down.2.down)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

private theorem uliftCylinderIso_face (K : SSet.{v}) (i : Fin 2) :
    IntervalCorrespondence.intervalFace _ i ≫ (uliftCylinderIso.{v, w} K).hom =
      (SSet.uliftFunctor.{w, v}).map (IntervalCorrespondence.intervalFace K i) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

private theorem uliftCylinderIso_snd (K : SSet.{v}) :
    (uliftCylinderIso.{v, w} K).hom ≫ (SSet.uliftFunctor.{w, v}).map (snd K (Δ[1] : SSet.{v})) ≫
      (uliftStdIso.{v, w} ⦋1⦌).hom = snd _ _ := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

private theorem uliftCylinderIso_intervalEdge (K : SSet.{v}) (x : K _⦋0⦌) :
    IntervalCorrespondence.intervalEdge (K := (SSet.uliftFunctor.{w, v}).obj K) (ULift.up x) ≫
        (uliftCylinderIso.{v, w} K).hom =
      (uliftStdIso.{v, w} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{w, v}).map (IntervalCorrespondence.intervalEdge x) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The universe lift of a coCartesian edge is coCartesian. -/
private theorem isCocartesianEdge_uliftFunctor_map {X Y : SSet.{v}} (p : X ⟶ Y)
    (e : (Δ[1] : SSet.{v}) ⟶ X) (he : IsCocartesianEdge p e) :
    IsCocartesianEdge ((SSet.uliftFunctor.{w, v}).map p)
      ((uliftStdIso.{v, w} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{w, v}).map e) := by
  let L := SSet.uliftFunctor.{w, v}
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
  intro n d c sq hed
  let m := 0 + n + 2
  let A := uliftHornIso.{v, w} m 0
  let B := uliftStdIso.{v, w} ⦋m⦌
  let C := uliftStdIso.{v, w} ⦋1⦌
  let ff := fullyFaithfulSSetULift.{v, w}
  let d₀ := ff.preimage (A.hom ≫ d)
  let c₀ := ff.preimage (B.hom ≫ c)
  have hs : d₀ ≫ p = (horn m 0).ι ≫ c₀ := by
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage,
      Category.assoc, sq.w, ← Category.assoc, uliftHornIso_ι, Category.assoc]
  have hInit : C.hom ≫ LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{max v w} n =
      L.map (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{v} n) ≫ A.hom := by
    apply (cancel_mono (horn m 0).ι).1
    rw [Category.assoc, Category.assoc, uliftHornIso_ι, ← Functor.map_comp_assoc,
      LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι,
      LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
    rfl
  have hd : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ d₀ = e := by
    apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← hInit, Category.assoc, hed]
    exact C.hom_inv_id_assoc _
  obtain ⟨k⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1 he n ⟨hs⟩ hd).exists_lift
  refine CommSq.HasLift.mk' ⟨B.inv ≫ L.map k.l, ?_, ?_⟩
  · apply (cancel_epi A.hom).1
    rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
      ← Functor.map_comp, k.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← Functor.map_comp, k.fac_right, ff.map_preimage, B.inv_hom_id_assoc]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Universe lifts preserve adjunctions.** If `F : C ⟶ D` is left adjoint to `G`, then the lift
of `F` along `SSet.uliftFunctor.{w, v}` is left adjoint to the lift of `G`. -/
theorem IsQuasicategoryLeftAdjoint.uliftFunctor_map {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint F G) :
    IsQuasicategoryLeftAdjoint ((SSet.uliftFunctor.{w, v}).map F)
      ((SSet.uliftFunctor.{w, v}).map G) := by
  let L := SSet.uliftFunctor.{w, v}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  obtain ⟨M, hMF, hMG⟩ := adj
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L SSet.uliftFunctor; infer_instance
  let pL : L.obj M.total ⟶ (Δ[1] : SSet.{max v w}) :=
    L.map M.projection ≫ (uliftStdIso.{v, w} ⦋1⦌).hom
  have hpL_cart : IsCartesianFibration pL :=
    isCartesianFibration_comp_iso (L.map M.projection) (uliftStdIso.{v, w} ⦋1⦌)
      (isCartesianFibration_ulift M.cartesian)
  have hpL_cocart : IsCartesianFibration (SSet.opFunctor.map pL) := by
    change IsCartesianFibration
      (SSet.opFunctor.map (L.map M.projection ≫ (uliftStdIso.{v, w} ⦋1⦌).hom))
    rw [SSet.opFunctor.map_comp]
    exact isCartesianFibration_comp_iso _ (SSet.opFunctor.mapIso (uliftStdIso.{v, w} ⦋1⦌))
      (isCartesianFibration_ulift M.cocartesian)
  let fiberIso (i : Fin 2) : L.obj (correspondenceFiber M.projection i) ≅
      correspondenceFiber pL i := by
    have pb := (IsPullback.of_hasPullback M.projection
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{v}) ⟶ Δ[1])).map L
    have pb' : IsPullback (L.map (pullback.fst M.projection _))
        (L.map (pullback.snd M.projection _) ≫ (uliftStdIso.{v, w} ⦋0⦌).hom)
        pL (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{max v w}) ⟶ Δ[1]) :=
      pb.of_iso (Iso.refl _) (Iso.refl _) (uliftStdIso.{v, w} ⦋0⦌) (uliftStdIso.{v, w} ⦋1⦌)
        (by simp) (by simp) (by simp [pL]) (by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl)
    exact pb'.isoPullback
  let M_L : QuasicategoryAdjunction (L.obj C) (L.obj D) :=
    { total := L.obj M.total
      projection := pL
      source := L.map M.source ≫ (fiberIso 0).hom
      target := L.map M.target ≫ (fiberIso 1).hom
      sourceEquivalence := SSet.categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map M.sourceEquivalence)
        (SSet.categoricalEquivalences.of_isIso _)
      targetEquivalence := SSet.categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map M.targetEquivalence)
        (SSet.categoricalEquivalences.of_isIso _)
      sourceQuasicategory := inferInstance
      targetQuasicategory := inferInstance
      cartesian := hpL_cart
      cocartesian := hpL_cocart }
  have hSrcInc : M_L.sourceInclusion = L.map M.sourceInclusion := by
    change (L.map M.source ≫ (fiberIso 0).hom) ≫ pullback.fst pL _ = _
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← L.map_comp]
  have hTgtInc : M_L.targetInclusion = L.map M.targetInclusion := by
    change (L.map M.target ≫ (fiberIso 1).hom) ≫ pullback.fst pL _ = _
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← L.map_comp]
  refine ⟨M_L, ?_, ?_⟩
  · obtain ⟨cyl, hcocart⟩ := hMF
    refine ⟨⟨(uliftCylinderIso C).hom ≫ L.map cyl.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change (uliftCylinderIso C).hom ≫ L.map cyl.hom ≫ L.map M.projection ≫
        (uliftStdIso.{v, w} ⦋1⦌).hom = snd _ _
      rw [← L.map_comp_assoc, cyl.over, uliftCylinderIso_snd]
    · rw [← Category.assoc, uliftCylinderIso_face, ← L.map_comp, cyl.atSource, hSrcInc]
    · rw [← Category.assoc, uliftCylinderIso_face, ← L.map_comp, cyl.atTarget, L.map_comp,
        hTgtInc]
    · obtain ⟨x₀, rfl⟩ := ULift.up_surjective x
      rw [← Category.assoc, uliftCylinderIso_intervalEdge, Category.assoc, ← L.map_comp]
      exact (isCocartesianEdge_comp_iso_iff (L.map M.projection) (uliftStdIso.{v, w} ⦋1⦌) _).2
        (isCocartesianEdge_uliftFunctor_map M.projection _ (hcocart x₀))
  · obtain ⟨cyl, hcart⟩ := hMG
    refine ⟨⟨(uliftCylinderIso D).hom ≫ L.map cyl.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
    · change (uliftCylinderIso D).hom ≫ L.map cyl.hom ≫ L.map M.projection ≫
        (uliftStdIso.{v, w} ⦋1⦌).hom = snd _ _
      rw [← L.map_comp_assoc, cyl.over, uliftCylinderIso_snd]
    · rw [← Category.assoc, uliftCylinderIso_face, ← L.map_comp, cyl.atSource, L.map_comp,
        hSrcInc]
    · rw [← Category.assoc, uliftCylinderIso_face, ← L.map_comp, cyl.atTarget, hTgtInc]
    · obtain ⟨y₀, rfl⟩ := ULift.up_surjective y
      rw [← Category.assoc, uliftCylinderIso_intervalEdge, Category.assoc, ← L.map_comp]
      have h := isCartesianEdge_probeLiftEquiv M.projection _ (hcart y₀)
      rw [probeLiftEquiv_eq] at h
      exact isCartesianEdge_comp (L.map M.projection) (uliftStdIso.{v, w} ⦋1⦌).hom _ h
        (isCartesianEdge_of_isIso _ _)

end

end HigherToposTheory
