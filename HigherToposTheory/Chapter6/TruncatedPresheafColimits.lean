module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.TruncatedObjectLocalizations

import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.SheafLimits

/-!
# Finite limits and filtered colimits of truncated presheaves

Let `C` be a small simplicial set. The ∞-category `𝒫(C)` of presheaves of small spaces on `C` has
finite limits and small colimits, and its `k`-truncated objects are closed under small filtered
colimits. The last statement holds because filtered colimits of spaces are left exact
([HTT Example 7.3.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787)).

Here `𝒫(C)` is the original ∞-category of presheaves, regarded in a common ambient universe with a
target. So we also show that a universe lift neither changes the `k`-truncated objects
(`isTruncatedObject_uliftFunctor_iff`) nor the existence of finite limits.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.FunctorFilteredColimits
open LeanFormalizations.Quasicategories (boundaryLastVertex fullyFaithfulSSetULift uliftStdIso)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Universe lifts -/

private def liftedBoundaryIso (n : ℕ) :
    (SSet.uliftFunctor.{w, v}).obj (∂Δ[n] : SSet.{v}) ≅ (∂Δ[n] : SSet.{max v w}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- **Truncated objects do not depend on the ambient universe.** -/
theorem isTruncatedObject_uliftFunctor_iff {C : SSet.{v}} [C.Quasicategory] {k : ℤ} (c : C _⦋0⦌) :
    IsTruncatedObject k (C := (SSet.uliftFunctor.{w, v}).obj C) (ULift.up c) ↔
      IsTruncatedObject k c := by
  let F := SSet.uliftFunctor.{w, v}
  let : (F.obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  let ff := fullyFaithfulSSetULift.{v, w}
  rw [isTruncatedObject_iff_exists_boundary_extension,
    isTruncatedObject_iff_exists_boundary_extension]
  refine forall₂_congr fun m _ ↦ ?_
  let b := liftedBoundaryIso.{v, w} (m + 1)
  let d := uliftStdIso.{v, w} ⦋m + 1⦌
  have hi : b.hom ≫ (boundary (m + 1)).ι = F.map (boundary (m + 1)).ι ≫ d.hom := rfl
  constructor
  · intro h f hf
    obtain ⟨g, hg⟩ := h (b.inv ≫ F.map f) (congrArg ULift.up hf)
    refine ⟨ff.preimage (d.hom ≫ g), ff.map_injective ?_⟩
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← hi,
      Category.assoc, hg, Iso.hom_inv_id_assoc]
  · intro h f hf
    let f' := ff.preimage (b.hom ≫ f)
    have hv := congrArg (fun a : F.obj (∂Δ[m + 1] : SSet.{v}) ⟶ F.obj C ↦
      a.app (op ⦋0⦌) (ULift.up (boundaryLastVertex.{v} m))) (ff.map_preimage (b.hom ≫ f))
    change ULift.up (f'.app (op ⦋0⦌) (boundaryLastVertex m)) =
      f.app (op ⦋0⦌) (boundaryLastVertex m) at hv
    rw [hf] at hv
    obtain ⟨g, hg⟩ := h f' (ULift.up.inj hv)
    refine ⟨d.inv ≫ F.map g, (cancel_epi b.hom).1 ?_⟩
    rw [← Category.assoc, hi, Category.assoc, d.hom_inv_id_assoc, ← Functor.map_comp, hg]
    exact ff.map_preimage _

/-- The existence of finite colimits does not depend on the ambient universe. -/
private theorem admitsFiniteColimits_uliftFunctor {C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C) :
    AdmitsFiniteColimits ((SSet.uliftFunctor.{w, v}).obj C) := by
  intro K hK p
  let : ((SSet.uliftFunctor.{w, v}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  let : FunctorToTypes.Small.{v} K := fun d ↦ inferInstance
  let J : SSet.{v} := FunctorToTypes.shrink.{v} K
  let e := IndAmbient.shrinkLiftIso.{v, w} K
  have hJ : J.Finite := by
    rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{v, 0},
      ← LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{v, w}]
    exact ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK).of_mono e.hom
  let ff := fullyFaithfulSSetULift.{v, w}
  obtain ⟨c, hc, hcolim⟩ := hC J (ff.preimage (e.hom ≫ p))
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{v, w} c, ?_,
    (isColimitDiagram_iff_of_iso e.symm _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{v, w} c).2 hcolim)⟩
  have h : simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{v, w} c = e.hom ≫ p :=
    (IndAmbient.liftCone_diagram.{v, w} c).trans
      ((congrArg (SSet.uliftFunctor.{w, v}).map hc).trans (ff.map_preimage _))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ IndAmbient.liftCone.{v, w} c)
      (simplicialRightConeDiagram.naturality e.inv).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) h).trans (e.inv_hom_id_assoc p))))

/-! ### Presheaves -/

/-- The ∞-category of functors from a simplicial set to spaces has finite limits. -/
private theorem admitsFiniteColimits_op_functorSpaces (S : SSet.{u + 1}) :
    AdmitsFiniteColimits ((ihom S).obj spaces.{u}).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨c, hc, hlim⟩ := exists_limitDiagram_functorSimplicialSet p fun a ↦ by
    obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      admitsFiniteColimits_op_spaces K (p ≫ evalAtVertex a spaces.{u})
    exact ⟨_, (simplicialOvercategoryVertexEquiv _ c).property,
      (isInfinityLimit_iff_isLimitDiagram _ c).1 hc⟩
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- **Presheaves have finite limits.** -/
theorem PresheafAmbient.admitsFiniteColimits_op_presheaves (C : SSet.{u}) :
    AdmitsFiniteColimits (PresheafAmbient.presheaves.{u, w} C).op := by
  let P := printedPresheaves C
  let : P.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact admitsFiniteColimits_uliftFunctor.{u + 1, w} (admitsFiniteColimits_op_functorSpaces _)

private theorem small_shrink {K : SSet.{max (u + 1) w}} [hK : FunctorToTypes.Small.{u} K] :
    ∃ _ : FunctorToTypes.Small.{u + 1} K,
      FunctorToTypes.Small.{u} (FunctorToTypes.shrink.{u + 1} K) := by
  have h : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  exact ⟨h, fun d ↦ small_of_injective
    (((IndAmbient.shrinkLiftIso.{u + 1, w} K).app d).toEquiv.injective.comp ULift.up_injective)⟩

/-- **Presheaves have small colimits**, for diagrams in any common ambient universe. -/
theorem PresheafAmbient.exists_colimitDiagram_presheaves_of_small (C : SSet.{u})
    {K : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ PresheafAmbient.presheaves.{u, w} C) :
    ∃ c : simplicialRightCone K ⟶ PresheafAmbient.presheaves.{u, w} C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c := by
  obtain ⟨_, _⟩ := small_shrink.{u, w} (K := K)
  let e := IndAmbient.shrinkLiftIso.{u + 1, w} K
  let ff := fullyFaithfulSSetULift.{u + 1, w}
  let p' : FunctorToTypes.shrink.{u + 1} K ⟶ printedPresheaves C := ff.preimage (e.hom ≫ p)
  obtain ⟨c, hc, hcolim⟩ := exists_colimitDiagram_functorSpaces p'
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u + 1, w} c, ?_,
    (isColimitDiagram_iff_of_iso e.symm _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, w} c).2 hcolim)⟩
  have h : simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{u + 1, w} c = e.hom ≫ p :=
    (IndAmbient.liftCone_diagram.{u + 1, w} c).trans
      ((congrArg (SSet.uliftFunctor.{w, u + 1}).map hc).trans (ff.map_preimage _))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ IndAmbient.liftCone.{u + 1, w} c)
      (simplicialRightConeDiagram.naturality e.inv).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) h).trans (e.inv_hom_id_assoc p))))

private theorem isTruncatedObject_functorSpaces_colimit (S : SSet.{u + 1}) {k : ℤ}
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsFiltered K)
    (q : simplicialRightCone K ⟶ (ihom S).obj spaces.{u}) (hq : IsColimitDiagram q)
    (h : ∀ x : K _⦋0⦌, IsTruncatedObject k
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) :
    IsTruncatedObject k (colimitConeApex q) := by
  let : ((ihom S).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨L⟩ := hasLeftExactFilteredColimits_spaces K hK
  obtain ⟨M, -⟩ := L.exists_functorCategory S admitsFiniteColimits_op_spaces
  exact M.isTruncatedObject_colimitConeApex (admitsFiniteColimits_op_functorSpaces S) hq h

/-- **Filtered colimits of truncated presheaves are truncated.** The `k`-truncated presheaves on a
small simplicial set are closed under small `κ`-filtered colimits. -/
theorem PresheafAmbient.truncatedClosedUnderFilteredColimits (C : SSet.{u}) (k : ℤ)
    (κ : Cardinal.{u}) :
    TruncatedClosedUnderFilteredColimits.{u} (PresheafAmbient.presheaves.{u, w} C) k κ := by
  intro K hK hf q hq hx
  let P := printedPresheaves C
  obtain ⟨_, _⟩ := small_shrink.{u, w} (K := K)
  let J : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, w} K
  have hJ : IsFiltered J := by
    have h := (isKappaFiltered_iff_of_iso e κ).2 hf
    rw [isKappaFiltered_iff_shared,
      LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{u + 1, w},
      ← isKappaFiltered_iff_shared] at h
    have h' := h.of_le Cardinal.isRegular_aleph0 h.2.1.aleph0_le
    rwa [← isKappaFiltered_lift_iff.{u + 1, u, u + 1}, Cardinal.lift_aleph0] at h'
  let q' := simplicialRightConeFunctor.map e.hom ≫ q
  let r := IndAmbient.descendCone.{u + 1, w} q'
  have hr : IndAmbient.liftCone.{u + 1, w} r = q' := IndAmbient.liftCone_descendCone _
  have hrcolim : IsColimitDiagram r := (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, w} r).1
    (hr.symm ▸ (isColimitDiagram_iff_of_iso e q).1 hq)
  have hd : simplicialRightConeDiagram.app _ ≫ q' =
      e.hom ≫ simplicialRightConeDiagram.app K ≫ q := by
    change simplicialRightConeDiagram.app _ ≫ simplicialRightConeFunctor.map e.hom ≫ q = _
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map, Category.assoc]
  have hp : simplicialRightConePoint.app _ ≫ q' = simplicialRightConePoint.app K ≫ q := by
    change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map e.hom ≫ q = _
    rw [← Category.assoc, ← simplicialRightConePoint.naturality]
    rfl
  -- The base of the descended cone is truncated, hence so is its apex.
  have h := isTruncatedObject_functorSpaces_colimit _ (k := k) hJ r hrcolim fun x ↦ by
    refine (isTruncatedObject_uliftFunctor_iff.{u + 1, w} (C := P) _).1 ?_
    have hv : ULift.up.{w} ((simplicialRightConeDiagram.app J ≫ r).app (op ⦋0⦌) x) =
        (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (ULift.up x)) :=
      congrArg (fun f : (SSet.uliftFunctor.{w, u + 1}).obj J ⟶ PresheafAmbient.presheaves.{u, w} C ↦
        f.app (op ⦋0⦌) (ULift.up x))
        ((IndAmbient.liftCone_diagram.{u + 1, w} r).symm.trans
          ((congrArg (simplicialRightConeDiagram.app _ ≫ ·) hr).trans hd))
    exact hv ▸ hx _
  have hv : ULift.up.{w} (colimitConeApex r) =
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q) := by
    rw [← hp, ← hr]
    exact (congrArg SSet.yonedaEquiv (IndAmbient.liftCone_point.{u + 1, w} r)).symm
  exact hv ▸ (isTruncatedObject_uliftFunctor_iff.{u + 1, w} (C := P) _).2 h

end

end HigherToposTheory
