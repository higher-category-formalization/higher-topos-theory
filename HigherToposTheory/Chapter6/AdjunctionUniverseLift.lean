module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter4.GeometricUniverseLift
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CocartesianEdges
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CocartesianULift
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Adjunctions and localizations under a change of simplicial universe

[HTT §1.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=68) allows the ambient
universe to be enlarged. This module checks that the degreewise universe lift
`SSet.uliftFunctor.{w, v}` preserves adjunctions of quasicategories (HTT Definition 5.2.2.1) and
localization functors (HTT Definition 5.2.7.2), for an arbitrary larger universe.

* `IsQuasicategoryLeftAdjoint.ulift`: the lift of an adjunction is an adjunction.
* `IsLocalizationFunctor.ulift`: the lift of a localization functor is a localization functor.

The adjunction is transported through its interval correspondence: the lifted total space is a
Cartesian and coCartesian fibration over the walking arrow, its fibers are the lifted fibers, and
the associated cylinders lift along `SSet.uliftFunctor`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (uliftStdIso uliftHornIso uliftHornIso_ι
  fullyFaithfulSSetULift quasicategory_ulift_iff)
open scoped Simplicial

universe v w

namespace HigherToposTheory

noncomputable section

namespace AdjunctionUniverseLift


set_option backward.isDefEq.respectTransparency false in
private theorem uliftLastOuterHornFinalEdge (n : ℕ) :
    (uliftStdIso.{v, w} ⦋1⦌).hom ≫
        LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{max v w} n =
      (SSet.uliftFunctor.{w, v}).map (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{v} n) ≫
        (uliftHornIso.{v, w} (0 + n + 2) (Fin.last (0 + n + 2))).hom := by
  apply (cancel_mono (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
  rw [Category.assoc, Category.assoc, uliftHornIso_ι, ← Functor.map_comp_assoc,
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion,
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise lift of a Cartesian edge is Cartesian. -/
theorem isCartesianEdge_ulift {X Y : SSet.{v}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{v}) ⟶ X)
    (he : IsCartesianEdge p e) :
    IsCartesianEdge ((SSet.uliftFunctor.{w, v}).map p) ((uliftStdIso.{v, w} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{w, v}).map e) := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d c sq hed
  let m := 0 + n + 2
  let A := uliftHornIso.{v, w} m (Fin.last m)
  let B := uliftStdIso.{v, w} ⦋m⦌
  let C := uliftStdIso.{v, w} ⦋1⦌
  let ff := fullyFaithfulSSetULift.{v, w}
  let d₀ := ff.preimage (A.hom ≫ d)
  let c₀ := ff.preimage (B.hom ≫ c)
  have hs : d₀ ≫ p = (horn m (Fin.last m)).ι ≫ c₀ := by
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage,
      Category.assoc, sq.w, ← Category.assoc, uliftHornIso_ι, Category.assoc]
  have hd : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ d₀ = e := by
    apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← uliftLastOuterHornFinalEdge,
      Category.assoc, hed]
    exact C.hom_inv_id_assoc _
  obtain ⟨k⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p e).1 he n ⟨hs⟩ hd).exists_lift
  refine CommSq.HasLift.mk' ⟨B.inv ≫ (SSet.uliftFunctor.{w, v}).map k.l, ?_, ?_⟩
  · apply (cancel_epi A.hom).1
    rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
      ← Functor.map_comp, k.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← Functor.map_comp, k.fac_right, ff.map_preimage, B.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isCocartesianEdge_comp_iso_iff {X S T : SSet.{v}} (p : X ⟶ S) (e : S ≅ T)
    (u : (Δ[1] : SSet.{v}) ⟶ X) :
    IsCocartesianEdge (p ≫ e.hom) u ↔ IsCocartesianEdge p u := by
  simp only [isCocartesianEdge_iff_hasLift_firstOuterHorn]
  constructor
  · intro h n d c sq hu
    have sq' : CommSq d (horn (0 + n + 2) 0).ι (p ≫ e.hom) (c ≫ e.hom) :=
      ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨l⟩ := (h n sq' hu).exists_lift
    refine CommSq.HasLift.mk' ⟨l.l, l.fac_left, ?_⟩
    apply (cancel_mono e.hom).1
    rw [Category.assoc]; exact l.fac_right
  · intro h n d c sq hu
    have sq' : CommSq d (horn (0 + n + 2) 0).ι p (c ≫ e.inv) :=
      ⟨by apply (cancel_mono e.hom).1; simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
          exact sq.w⟩
    obtain ⟨l⟩ := (h n sq' hu).exists_lift
    refine CommSq.HasLift.mk' ⟨l.l, l.fac_left, ?_⟩
    rw [← Category.assoc, l.fac_right, Category.assoc, e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_comp_iso_iff {X S T : SSet.{v}} (p : X ⟶ S) (e : S ≅ T)
    (u : (Δ[1] : SSet.{v}) ⟶ X) :
    IsCartesianEdge (p ≫ e.hom) u ↔ IsCartesianEdge p u := by
  simp only [isCartesianEdge_iff_hasLift_lastOuterHorn]
  constructor
  · intro h n d c sq hu
    have sq' : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι (p ≫ e.hom) (c ≫ e.hom) :=
      ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨l⟩ := (h n sq' hu).exists_lift
    refine CommSq.HasLift.mk' ⟨l.l, l.fac_left, ?_⟩
    apply (cancel_mono e.hom).1
    rw [Category.assoc]; exact l.fac_right
  · intro h n d c sq hu
    have sq' : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p (c ≫ e.inv) :=
      ⟨by apply (cancel_mono e.hom).1; simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
          exact sq.w⟩
    obtain ⟨l⟩ := (h n sq' hu).exists_lift
    refine CommSq.HasLift.mk' ⟨l.l, l.fac_left, ?_⟩
    rw [← Category.assoc, l.fac_right, Category.assoc, e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianFibration_comp_iso {X S T : SSet.{v}} (p : X ⟶ S) (e : S ≅ T)
    (hp : IsCartesianFibration p) : IsCartesianFibration (p ≫ e.hom) := by
  have hInner : InnerFibration (p ≫ e.hom) := by
    rw [SSet.innerFibration_iff]
    exact innerFibrations.comp_mem _ _ ((SSet.innerFibration_iff p).1 hp.1)
      (innerFibrations.of_isIso e.hom)
  refine ⟨hInner, fun g y hy ↦ ?_⟩
  obtain ⟨u, hu₀, hup, huCart⟩ := hp.2 (g ≫ e.inv) y (by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
    exact hy)
  refine ⟨u, hu₀, ?_, (isCartesianEdge_comp_iso_iff p e u).2 huCart⟩
  rw [← Category.assoc, hup, Category.assoc, e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise lift of a Cartesian fibration is a Cartesian fibration. -/
theorem isCartesianFibration_ulift {X Y : SSet.{v}} (p : X ⟶ Y)
    (hp : IsCartesianFibration p) : IsCartesianFibration ((SSet.uliftFunctor.{w, v}).map p) := by
  let ff := fullyFaithfulSSetULift.{v, w}
  have hInner : InnerFibration ((SSet.uliftFunctor.{w, v}).map p) := by
    rw [SSet.innerFibration_iff]
    intro K K' i hi
    cases hi with
    | intro j h0 hn =>
      rename_i m
      refine ⟨fun {d c} sq ↦ ?_⟩
      let A := uliftHornIso.{v, w} (m + 2) j
      let B := uliftStdIso.{v, w} ⦋m + 2⦌
      let d₀ := ff.preimage (A.hom ≫ d)
      let c₀ := ff.preimage (B.hom ≫ c)
      have hs : d₀ ≫ p = (horn (m + 2) j).ι ≫ c₀ := by
        apply ff.map_injective
        rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage,
          Category.assoc, sq.w, ← Category.assoc, uliftHornIso_ι, Category.assoc]
      have hrlp := (SSet.innerFibration_iff p).1 hp.1 _ (innerHornInclusions.intro j h0 hn)
      obtain ⟨k⟩ := (hrlp.sq_hasLift ⟨hs⟩).exists_lift
      refine CommSq.HasLift.mk' ⟨B.inv ≫ (SSet.uliftFunctor.{w, v}).map k.l, ?_, ?_⟩
      · apply (cancel_epi A.hom).1
        rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
          ← Functor.map_comp, k.fac_left, ff.map_preimage]
      · rw [Category.assoc, ← Functor.map_comp, k.fac_right, ff.map_preimage, B.inv_hom_id_assoc]
  refine ⟨hInner, fun g y hy ↦ ?_⟩
  let g₀ : (Δ[1] : SSet.{v}) ⟶ Y := ff.preimage ((uliftStdIso.{v, w} ⦋1⦌).hom ≫ g)
  let y₀ : (Δ[0] : SSet.{v}) ⟶ X := ff.preimage ((uliftStdIso.{v, w} ⦋0⦌).hom ≫ y)
  have hδ : (uliftStdIso.{v, w} ⦋0⦌).hom ≫ stdSimplex.δ (0 : Fin 2) =
      (SSet.uliftFunctor.{w, v}).map (stdSimplex.δ (0 : Fin 2)) ≫ (uliftStdIso.{v, w} ⦋1⦌).hom := rfl
  have hy₀ : y₀ ≫ p = stdSimplex.δ (0 : Fin 2) ≫ g₀ := by
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc, hy,
      ← Category.assoc, hδ, Category.assoc]
  obtain ⟨e₀, he₀_tgt, he₀_p, he₀_cart⟩ := hp.2 g₀ y₀ hy₀
  refine ⟨(uliftStdIso.{v, w} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{w, v}).map e₀, ?_, ?_, isCartesianEdge_ulift p e₀ he₀_cart⟩
  · apply (cancel_epi (uliftStdIso.{v, w} ⦋0⦌).hom).1
    rw [← Category.assoc, ← Category.assoc, hδ, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, ← Functor.map_comp, he₀_tgt, ff.map_preimage]
  · rw [Category.assoc, ← Functor.map_comp, he₀_p, ff.map_preimage, Iso.inv_hom_id_assoc]

/-- The lift of a product with the interval. -/
def uliftIntervalProdIso (K : SSet.{v}) :
    (SSet.uliftFunctor.{w, v}).obj K ⊗ (Δ[1] : SSet.{max v w}) ≅ (SSet.uliftFunctor.{w, v}).obj (K ⊗ (Δ[1] : SSet.{v})) :=
  tensorIso (Iso.refl ((SSet.uliftFunctor.{w, v}).obj K)) (uliftStdIso.{v, w} ⦋1⦌).symm ≪≫
    asIso (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{w, v}) K (Δ[1] : SSet.{v}))

private theorem inv_μ_fst (K : SSet.{v}) :
    inv (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{w, v}) K Δ[1]) ≫ fst ((SSet.uliftFunctor.{w, v}).obj K) ((SSet.uliftFunctor.{w, v}).obj Δ[1]) = (SSet.uliftFunctor.{w, v}).map (fst K Δ[1]) := by
  rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]

private theorem inv_μ_snd (K : SSet.{v}) :
    inv (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{w, v}) K Δ[1]) ≫ snd ((SSet.uliftFunctor.{w, v}).obj K) ((SSet.uliftFunctor.{w, v}).obj Δ[1]) = (SSet.uliftFunctor.{w, v}).map (snd K Δ[1]) := by
  rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]

theorem uliftIntervalProdIso_ι₀ (K : SSet.{v}) :
    SSet.ι₀ ≫ (uliftIntervalProdIso K).hom = (SSet.uliftFunctor.{w, v}).map (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) := by
  rw [uliftIntervalProdIso, Iso.trans_hom, asIso_hom, ← Category.assoc, ← IsIso.eq_comp_inv]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, inv_μ_fst, ← Functor.map_comp]
    simp [SSet.ι₀, tensorIso]
  · rw [Category.assoc, Category.assoc, inv_μ_snd, ← Functor.map_comp]
    simp only [SSet.ι₀, tensorIso, Iso.refl_hom, Iso.symm_hom,
      CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd_assoc]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    rfl

theorem uliftIntervalProdIso_ι₁ (K : SSet.{v}) :
    SSet.ι₁ ≫ (uliftIntervalProdIso K).hom = (SSet.uliftFunctor.{w, v}).map (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) := by
  rw [uliftIntervalProdIso, Iso.trans_hom, asIso_hom, ← Category.assoc, ← IsIso.eq_comp_inv]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, inv_μ_fst, ← Functor.map_comp]
    simp [SSet.ι₁, tensorIso]
  · rw [Category.assoc, Category.assoc, inv_μ_snd, ← Functor.map_comp]
    simp only [SSet.ι₁, tensorIso, Iso.refl_hom, Iso.symm_hom,
      CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd_assoc]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    rfl

theorem uliftIntervalProdIso_snd (K : SSet.{v}) :
    (uliftIntervalProdIso K).hom ≫ (SSet.uliftFunctor.{w, v}).map (snd K (Δ[1] : SSet.{v})) ≫
        (uliftStdIso.{v, w} ⦋1⦌).hom =
      snd ((SSet.uliftFunctor.{w, v}).obj K) (Δ[1] : SSet.{max v w}) := by
  rw [uliftIntervalProdIso, Iso.trans_hom, asIso_hom, Category.assoc,
    ← Category.assoc (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{w, v}) K Δ[1]), Functor.Monoidal.μ_snd,
    ← Category.assoc, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
    CartesianMonoidalCategory.tensorHom_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem uliftIntervalProdIso_intervalEdge (K : SSet.{v}) (x : K _⦋0⦌) :
    IntervalCorrespondence.intervalEdge (ULift.up x : ((SSet.uliftFunctor.{w, v}).obj K) _⦋0⦌) ≫
        (uliftIntervalProdIso K).hom =
      (uliftStdIso.{v, w} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{w, v}).map (IntervalCorrespondence.intervalEdge x) := by
  apply (cancel_mono (asIso (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{w, v}) K Δ[1])).inv).1
  rw [uliftIntervalProdIso, Iso.trans_hom, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · have hfst : (asIso (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{w, v}) K Δ[1])).inv ≫ fst ((SSet.uliftFunctor.{w, v}).obj K) ((SSet.uliftFunctor.{w, v}).obj Δ[1]) =
        (SSet.uliftFunctor.{w, v}).map (fst K Δ[1]) := by rw [asIso_inv, IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
    rw [Category.assoc, Category.assoc, hfst, Category.assoc, ← Functor.map_comp]
    simp only [IntervalCorrespondence.intervalEdge, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
      CartesianMonoidalCategory.lift_fst]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  · have hsnd : (asIso (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{w, v}) K Δ[1])).inv ≫ snd ((SSet.uliftFunctor.{w, v}).obj K) ((SSet.uliftFunctor.{w, v}).obj Δ[1]) =
        (SSet.uliftFunctor.{w, v}).map (snd K Δ[1]) := by rw [asIso_inv, IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
    rw [Category.assoc, Category.assoc, hsnd, Category.assoc, ← Functor.map_comp]
    simp only [IntervalCorrespondence.intervalEdge, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
      CartesianMonoidalCategory.lift_snd]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

end AdjunctionUniverseLift

open AdjunctionUniverseLift

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The degreewise universe lift `SSet.uliftFunctor.{w, v}` preserves adjunctions of
quasicategories, for an arbitrary larger universe. -/
theorem IsQuasicategoryLeftAdjoint.ulift {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint F G) :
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
      (isCartesianFibration_ulift M.projection M.cartesian)
  have hpL_cocart : IsCartesianFibration (SSet.opFunctor.map pL) := by
    change IsCartesianFibration
      (SSet.opFunctor.map (L.map M.projection ≫ (uliftStdIso.{v, w} ⦋1⦌).hom))
    rw [SSet.opFunctor.map_comp]
    exact isCartesianFibration_comp_iso _ (SSet.opFunctor.mapIso (uliftStdIso.{v, w} ⦋1⦌))
      (isCartesianFibration_ulift (SSet.opFunctor.map M.projection) M.cocartesian)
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
    refine ⟨⟨(uliftIntervalProdIso C).hom ≫ L.map cyl.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change (uliftIntervalProdIso C).hom ≫ L.map cyl.hom ≫ L.map M.projection ≫
        (uliftStdIso.{v, w} ⦋1⦌).hom = snd _ _
      rw [← L.map_comp_assoc, cyl.over, uliftIntervalProdIso_snd]
    · have hAt0 : ι₀ ≫ cyl.hom = M.sourceInclusion := cyl.atSource
      change (ι₀ ≫ (uliftIntervalProdIso C).hom) ≫ L.map cyl.hom = _
      rw [uliftIntervalProdIso_ι₀, ← L.map_comp, hAt0, hSrcInc]
    · have hAt1 : ι₁ ≫ cyl.hom = F ≫ M.targetInclusion := cyl.atTarget
      change (ι₁ ≫ (uliftIntervalProdIso C).hom) ≫ L.map cyl.hom = _
      rw [uliftIntervalProdIso_ι₁, ← L.map_comp, hAt1, L.map_comp, hTgtInc]
    · obtain ⟨x₀, rfl⟩ := ULift.up_surjective x
      rw [← Category.assoc, uliftIntervalProdIso_intervalEdge C x₀, Category.assoc,
        ← L.map_comp]
      exact (isCocartesianEdge_comp_iso_iff (L.map M.projection) (uliftStdIso.{v, w} ⦋1⦌) _).2
        ((isCocartesianEdge_iff_shared _ _).2
          (HigherToposTheory.isCocartesianEdge_ulift.{v, w} M.projection _
            ((isCocartesianEdge_iff_shared _ _).1 (hcocart x₀))))
  · obtain ⟨cyl, hcart⟩ := hMG
    refine ⟨⟨(uliftIntervalProdIso D).hom ≫ L.map cyl.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
    · change (uliftIntervalProdIso D).hom ≫ L.map cyl.hom ≫ L.map M.projection ≫
        (uliftStdIso.{v, w} ⦋1⦌).hom = snd _ _
      rw [← L.map_comp_assoc, cyl.over, uliftIntervalProdIso_snd]
    · have hAt0 : ι₀ ≫ cyl.hom = G ≫ M.sourceInclusion := cyl.atSource
      change (ι₀ ≫ (uliftIntervalProdIso D).hom) ≫ L.map cyl.hom = _
      rw [uliftIntervalProdIso_ι₀, ← L.map_comp, hAt0, L.map_comp, hSrcInc]
    · have hAt1 : ι₁ ≫ cyl.hom = M.targetInclusion := cyl.atTarget
      change (ι₁ ≫ (uliftIntervalProdIso D).hom) ≫ L.map cyl.hom = _
      rw [uliftIntervalProdIso_ι₁, ← L.map_comp, hAt1, hTgtInc]
    · obtain ⟨y₀, rfl⟩ := ULift.up_surjective y
      rw [← Category.assoc, uliftIntervalProdIso_intervalEdge D y₀, Category.assoc,
        ← L.map_comp]
      exact (isCartesianEdge_comp_iso_iff (L.map M.projection) (uliftStdIso.{v, w} ⦋1⦌) _).2
        (isCartesianEdge_ulift M.projection _ (hcart y₀))

/-- The degreewise universe lift preserves localization functors (HTT Definition 5.2.7.2). -/
theorem IsLocalizationFunctor.ulift {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsLocalizationFunctor f) :
    IsLocalizationFunctor ((SSet.uliftFunctor.{w, v}).map f) := by
  obtain ⟨g, adj, hg⟩ := hf
  exact ⟨(SSet.uliftFunctor.{w, v}).map g, adj.ulift, (isFullyFaithful_ulift_iff g).2 hg⟩

end

end HigherToposTheory
