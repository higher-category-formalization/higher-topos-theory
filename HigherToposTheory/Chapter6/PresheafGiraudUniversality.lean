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

/-- The printed presheaves have disjoint coproducts by the original spaces
theorem and pointwise evaluation. -/
theorem hasDisjointCoproducts_printedPresheaves_original (A : SSet.{u}) :
    DisjointCoproductPullback.HasDisjointCoproducts (printedPresheaves A) :=
  hasDisjointCoproducts_functorSpaces _ spaces_hasDisjointCoproducts_original


end HigherToposTheory
