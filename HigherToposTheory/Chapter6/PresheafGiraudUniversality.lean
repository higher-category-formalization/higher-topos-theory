module

public import HigherToposTheory.Chapter6.PresheafDisjointCoproducts
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafUniversalColimits
public import HigherToposTheory.Chapter6.SpacesUniversalColimits
public import HigherToposTheory.Chapter6.SpacesDisjointCoproducts
public import HigherToposTheory.Chapter6.PresheafGiraudLimits
public import HigherToposTheory.Chapter6.PresheafGiraudColimits
import all HigherToposTheory.Chapter5.IndAmbientArrows
import all HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
import all HigherToposTheory.Chapter5.PrintedYonedaLimits

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

open IndAmbient

set_option backward.isDefEq.respectTransparency false in
private theorem uliftLastOuterHornFinalEdge (n : ℕ) :
    lastOuterHornFinalEdge.{max v w} n ≫ (uliftHornIso.{v,w} (0+n+2) (Fin.last (0+n+2))).inv =
      (uliftStdIso.{v,w} ⦋1⦌).inv ≫ IndAmbient.lift.{v,w}.map (lastOuterHornFinalEdge.{v} n) := by
  let V := IndAmbient.lift.{v,w}
  let b := uliftHornIso.{v,w} (0 + n + 2) (Fin.last (0 + n + 2))
  let a := uliftStdIso.{v,w} ⦋0 + n + 2⦌
  let i := (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι
  have hi : b.hom ≫ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι = V.map i ≫ a.hom :=
    uliftHornIso_ι _ _
  apply (cancel_mono (b.hom ≫ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι)).1
  rw [Category.assoc, Iso.inv_hom_id_assoc, lastOuterHornFinalEdge_comp_inclusion,
    hi, Category.assoc, ← Category.assoc (V.map (lastOuterHornFinalEdge.{v} n)),
    ← Functor.map_comp]
  dsimp only [i]
  rw [lastOuterHornFinalEdge_comp_inclusion]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_ulift {E B : SSet.{v}} (p : E ⟶ B)
    (e : (Δ[1] : SSet.{v}) ⟶ E) (h : IsCartesianEdge p e) :
    IsCartesianEdge (IndAmbient.lift.{v,w}.map p)
      ((uliftStdIso.{v,w} ⦋1⦌).inv ≫ IndAmbient.lift.{v,w}.map e) := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d c sq hd
  let V := IndAmbient.lift.{v,w}
  let ff := fullyFaithfulSSetULift.{v,w}
  let b := uliftHornIso.{v,w} (0 + n + 2) (Fin.last (0 + n + 2))
  let a := uliftStdIso.{v,w} ⦋0 + n + 2⦌
  let i := (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let d₀ := ff.preimage (b.hom ≫ d)
  let c₀ := ff.preimage (a.hom ≫ c)
  have hf : V.map d₀ = b.hom ≫ d := ff.map_preimage _
  have hg : V.map c₀ = a.hom ≫ c := ff.map_preimage _
  have hi : b.hom ≫ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι = V.map i ≫ a.hom :=
    uliftHornIso_ι _ _
  have he : V.map (lastOuterHornFinalEdge.{v} n) ≫ b.hom =
      (uliftStdIso.{v,w} ⦋1⦌).hom ≫ lastOuterHornFinalEdge.{max v w} n := by
    have hE := uliftLastOuterHornFinalEdge.{v,w} n
    apply (cancel_mono b.inv).1
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, hE,
      Iso.hom_inv_id_assoc]
  have sq₀ : CommSq d₀ i p c₀ := by
    constructor
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, hf, hg, Category.assoc, sq.w, ← Category.assoc, hi, Category.assoc]
  have hd₀ : lastOuterHornFinalEdge n ≫ d₀ = e := by
    apply ff.map_injective
    rw [Functor.map_comp, hf, ← Category.assoc, he, Category.assoc, hd, Iso.hom_inv_id_assoc]
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p e).1 h n sq₀ hd₀).exists_lift
  apply CommSq.HasLift.mk'
  refine ⟨a.inv ≫ V.map l.l, ?_, ?_⟩
  · apply (cancel_epi b.hom).1
    rw [← Category.assoc, hi, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, l.fac_left, hf]
  · rw [Category.assoc, ← Functor.map_comp, l.fac_right, hg, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_of_ulift {E B : SSet.{v}} (p : E ⟶ B)
    (e : (Δ[1] : SSet.{v}) ⟶ E)
    (h : IsCartesianEdge (IndAmbient.lift.{v,w}.map p)
      ((uliftStdIso.{v,w} ⦋1⦌).inv ≫ IndAmbient.lift.{v,w}.map e)) :
    IsCartesianEdge p e := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn p e).2
  intro n d c sq hd
  let V := IndAmbient.lift.{v,w}
  let b := uliftHornIso.{v,w} (0 + n + 2) (Fin.last (0 + n + 2))
  let a := uliftStdIso.{v,w} ⦋0 + n + 2⦌
  let i := (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι
  have hi : b.hom ≫ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι = V.map i ≫ a.hom :=
    uliftHornIso_ι _ _
  have hi' : (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ a.inv = b.inv ≫ V.map i := by
    apply (cancel_epi b.hom).1
    rw [← Category.assoc, hi, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have he := uliftLastOuterHornFinalEdge.{v,w} n
  have sq' : CommSq (b.inv ≫ V.map d)
      (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι (V.map p) (a.inv ≫ V.map c) := by
    constructor
    rw [Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp, ← Category.assoc,
      ← hi', Category.assoc]
  have hf : lastOuterHornFinalEdge.{max v w} n ≫ (b.inv ≫ V.map d) =
      (uliftStdIso.{v,w} ⦋1⦌).inv ≫ V.map e := by
    rw [← Category.assoc, he, Category.assoc, ← Functor.map_comp, hd]
  obtain ⟨hs⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 h n sq' hf).exists_lift
  let ff := fullyFaithfulSSetULift.{v,w}
  let l := ff.preimage (a.hom ≫ hs.l)
  have hl : V.map l = a.hom ≫ hs.l := ff.map_preimage _
  apply CommSq.HasLift.mk'
  refine ⟨l, ?_, ?_⟩
  · apply ff.map_injective
    rw [Functor.map_comp, hl, ← Category.assoc, ← hi, Category.assoc,
      hs.fac_left, Iso.hom_inv_id_assoc]
  · apply ff.map_injective
    rw [Functor.map_comp, hl, Category.assoc, hs.fac_right, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem cartesian_arrow_of_ulift {C : SSet.{v}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (he : IsCartesianEdge (arrowEndpoint (IndAmbient.lift.{v,w}.obj C) 1)
      ((uliftStdIso.{v,w} ⦋1⦌).inv ≫ IndAmbient.lift.{v,w}.map e ≫ liftArrows.{v,w} C)) :
    IsCartesianEdge (arrowEndpoint C 1) e := by
  let : IsIso (liftArrows.{v,w} C) := isIso_liftArrows C
  have pb : IsPullback (liftArrows.{v,w} C) (IndAmbient.lift.{v,w}.map (arrowEndpoint C 1))
      (arrowEndpoint (IndAmbient.lift.{v,w}.obj C) 1) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(liftArrows_endpoint C 1).trans (Category.comp_id _).symm⟩
  apply isCartesianEdge_of_ulift (arrowEndpoint C 1) e
  apply isCartesianEdge_of_isPullback pb
  simpa only [Category.assoc] using he

set_option backward.isDefEq.respectTransparency false in
private theorem cartesian_arrow_ulift {C : SSet.{v}}
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (he : IsCartesianEdge (arrowEndpoint C 1) e) :
    IsCartesianEdge (arrowEndpoint (IndAmbient.lift.{v,w}.obj C) 1)
      ((uliftStdIso.{v,w} ⦋1⦌).inv ≫ IndAmbient.lift.{v,w}.map e ≫ liftArrows.{v,w} C) := by
  let : IsIso (liftArrows.{v,w} C) := isIso_liftArrows C
  let i := asIso (liftArrows.{v,w} C)
  have hh : i.inv ≫ IndAmbient.lift.{v,w}.map (arrowEndpoint C 1) =
      arrowEndpoint (IndAmbient.lift.{v,w}.obj C) 1 :=
    (Iso.inv_comp_eq _).2 (liftArrows_endpoint C 1).symm
  have pb : IsPullback i.inv (arrowEndpoint (IndAmbient.lift.{v,w}.obj C) 1)
      (IndAmbient.lift.{v,w}.map (arrowEndpoint C 1)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hh.trans (Category.comp_id _).symm⟩
  apply isCartesianEdge_of_isPullback pb
  change IsCartesianEdge _ (((uliftStdIso.{v,w} ⦋1⦌).inv ≫
    IndAmbient.lift.{v,w}.map e ≫ i.hom) ≫ i.inv)
  rw [Category.assoc, Category.assoc, i.hom_inv_id, Category.comp_id]
  exact isCartesianEdge_ulift _ _ he

private theorem exists_isInfinityColimit_of_cone {K T : SSet.{v}} (d : K ⟶ T)
      (h : ∃ q : simplicialRightCone K ⟶ T, simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q) :
      ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hc⟩ := h
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hc

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The small universal-colimit property transports with the actual
Cartesian transformations and their two cones. -/
theorem PresheafAmbient.hasSmallUniversalColimits (A : SSet.{u}) :
    HasSmallUniversalColimits.{max (u+1) w,u} (presheaves.{u,w} A) := by
  let C := printedPresheaves A
  let V := ambientLift.{u,w}
  let P := presheaves.{u,w} A
  have hNative : HasSmallUniversalColimits.{u+1,u} C :=
    printedPresheaves_hasSmallUniversalColimits A
  have hp : IsCartesianFibration (arrowEndpoint P 1) := by
    apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
    intro d
    let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{max (u+1) w}) := fun _ ↦ inferInstance
    obtain ⟨q, hq, hl⟩ := PresheafAmbient.exists_limitDiagram A d
    refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩, (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hl
  intro K hK
  apply (hasUniversalColimitsOfShape_iff_cartesianTransformation hp (fun d ↦ exists_isInfinityColimit_of_cone d (admitsSmallColimits A d))).2
  intro α hα ht
  let : FunctorToTypes.Small.{u+1} K := fun k ↦ _root_.small_lift.{_,u+1,u} (K.obj k)
  let J := FunctorToTypes.shrink.{u+1} K
  let e := shrinkLiftIso.{u+1,w} K
  let : FunctorToTypes.Small.{u} J := fun k ↦
    small_of_injective (f := fun x ↦ e.hom.app k (ULift.up x))
      ((e.app k).toEquiv.injective.comp ULift.up_injective)
  let t := simplicialRightConeFunctor.map e.hom
  let : IsIso (liftArrows.{u+1,w} C) := isIso_liftArrows C
  let i := asIso (liftArrows.{u+1,w} C)
  let β := descendCone.{u+1,w} (t ≫ α ≫ i.inv)
  have hβ : liftCone.{u+1,w} β ≫ i.hom = t ≫ α := by
    change liftCone.{u+1,w} (descendCone.{u+1,w} (t ≫ (α ≫ i.inv))) ≫ i.hom = _
    rw [liftCone_descendCone]
    calc
      _ = t ≫ (α ≫ (i.inv ≫ i.hom)) := by simp only [Category.assoc]
      _ = _ := congrArg (t ≫ ·)
        ((congrArg (α ≫ ·) i.inv_hom_id).trans (Category.comp_id α))
  have hEnd (j : Fin 2) :
      liftCone.{u+1,w} (β ≫ arrowEndpoint C j) = t ≫ (α ≫ arrowEndpoint P j) := by
    have hE : i.hom ≫ arrowEndpoint P j = V.map (arrowEndpoint C j) := liftArrows_endpoint C j
    rw [← Category.assoc, ← hβ, Category.assoc, hE]
    unfold liftCone
    rw [Category.assoc, Functor.map_comp]
  have hb : IsCartesianTransformation β := by
    apply (isCartesianTransformation_iff_cartesianEdges β).2
    intro f
    let a := uliftJoinStdIso.{u+1,w} J ⦋0⦌
    let f' := (uliftStdIso.{u+1,w} ⦋1⦌).inv ≫ V.map f ≫ a.hom ≫ t
    have hf : f' ≫ α = (uliftStdIso.{u+1,w} ⦋1⦌).inv ≫
        V.map (f ≫ β) ≫ i.hom := by
      dsimp only [f']
      simp only [Category.assoc]
      rw [← hβ]
      unfold liftCone
      change _ ≫ _ ≫ a.hom ≫ (a.inv ≫ V.map β) ≫ i.hom = _
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
    apply cartesian_arrow_of_ulift (f ≫ β)
    rw [← show i.hom = liftArrows C from rfl, ← hf]
    exact (isCartesianTransformation_iff_cartesianEdges α).1 hα f'
  have hβT : IsColimitDiagram (β ≫ arrowEndpoint C 1) := by
    apply (isColimitDiagram_liftCone_iff _).1
    rw [hEnd 1]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).1 ht
  have hβS := (hasUniversalColimitsOfShape_iff_cartesianTransformation (hNative J).1
    (fun d ↦ exists_isInfinityColimit_of_cone d (exists_colimitDiagram_functorSpaces d))).1 (hNative J) β hb hβT
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).2
  change IsColimitDiagram (t ≫ (α ≫ arrowEndpoint P 0))
  rw [← hEnd 0]
  exact (isColimitDiagram_liftCone_iff _).2 hβS

/-- The printed presheaves have disjoint coproducts by the original spaces
theorem and pointwise evaluation. -/
theorem hasDisjointCoproducts_printedPresheaves_original (A : SSet.{u}) :
    DisjointCoproductPullback.HasDisjointCoproducts (printedPresheaves A) :=
  hasDisjointCoproducts_functorSpaces _ spaces_hasDisjointCoproducts_original


end HigherToposTheory
