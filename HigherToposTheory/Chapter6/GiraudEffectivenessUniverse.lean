module

public import HigherToposTheory.Chapter6.PresheafGiraudPointwise
public import HigherToposTheory.Chapter6.EffectiveGroupoidsInSpaces
import all HigherToposTheory.Chapter6.EffectiveGroupoidsInSpaces
import all HigherToposTheory.Chapter6.PresheafGiraudUniversality
import all HigherToposTheory.Chapter6.PresheafGiraudPointwise
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import all HigherToposTheory.Chapter5.IndAmbientArrows
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.TerminalShiftSimplicialObject
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn

/-!
# Effectiveness in the ambient lift of the original spaces

The outgoing Cartesian edge theorem in spaces applies on the original
ordinal diagram after descending the two colimit cones. The edge transported
back is the degree-zero edge of the supplied realization.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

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

private abbrev K := (simplexCategoryNerve.{u+1}).op
private abbrev K' := (simplexCategoryNerve.{w}).op


private def raiseOrdinalWide :
    (AsSmall.{u+1} SimplexCategory)ᵒᵖ ⥤ (AsSmall.{max (u+1) w} SimplexCategory)ᵒᵖ :=
  (AsSmall.down ⋙ AsSmall.up).op

private def lowerOrdinalWide :
    (AsSmall.{max (u+1) w} SimplexCategory)ᵒᵖ ⥤ (AsSmall.{u+1} SimplexCategory)ᵒᵖ :=
  (AsSmall.down ⋙ AsSmall.up).op

private def liftedOrdinalNerveWide :
    lift.{u+1,w}.obj (nerve (AsSmall.{u+1} SimplexCategory)ᵒᵖ) ≅
      nerve (AsSmall.{max (u+1) w} SimplexCategory)ᵒᵖ where
  hom :=
    { app := fun _ ↦ ↾fun x ↦ x.down ⋙ raiseOrdinalWide
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun x ↦ ULift.up (x ⋙ lowerOrdinalWide)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext d x
    apply ULift.ext
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  inv_hom_id := by
    ext d x
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

private def wideOrdinaryIso : lift.{u+1,w}.obj K.{u} ≅ K'.{max (u+1) w} :=
  lift.{u+1,w}.mapIso TerminalShift.indexIso.{u+1}.symm ≪≫ liftedOrdinalNerveWide ≪≫
    TerminalShift.indexIso.{max (u+1) w}

private def nativeZeroLeg : (Δ[1] : SSet.{u+1}) ⟶ simplicialRightCone K.{u} :=
  liftedNerveEdgeHom ((OrdinaryRightCone.apexIsTerminal OrdinalIndex.{u}).from
    (Join.left degreeZero.{u})) ≫ (liftedOrdinaryRightConeIso OrdinalIndex.{u}).hom ≫
      (simplicialRightConeFunctor.mapIso ordinaryIndexComparison.{u}).hom

private def wideAugmentationIso :
    lift.{u+1,w}.obj (simplicialRightCone K.{u}) ≅ augmentedSimplicialObjectIndex.{max (u+1) w} :=
  uliftJoinStdIso.{u+1,w} K.{u} ⦋0⦌ ≪≫
    simplicialRightConeFunctor.mapIso wideOrdinaryIso.{u,w} ≪≫ simplicialObjectAugmentationIso

set_option backward.isDefEq.respectTransparency false in
private theorem wideAugmentation_base :
    lift.{u+1,w}.map (simplicialRightConeDiagram.app K.{u}) ≫ wideAugmentationIso.{u,w}.hom =
      wideOrdinaryIso.{u,w}.hom ≫ simplicialObjectAugmentationInclusion := by
  let t := wideOrdinaryIso.{u,w}
  have hB : lift.{u+1,w}.map (simplicialRightConeDiagram.app K.{u}) ≫
      (uliftJoinStdIso.{u+1,w} K.{u} ⦋0⦌).hom =
        simplicialRightConeDiagram.app (lift.{u+1,w}.obj K.{u}) := uliftJoinStdIso_inl K.{u} ⦋0⦌
  change _ ≫ (uliftJoinStdIso.{u+1,w} K.{u} ⦋0⦌).hom ≫
    simplicialRightConeFunctor.map t.hom ≫ simplicialObjectAugmentationIso.hom = _
  rw [← Category.assoc, hB, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
    Functor.id_map, Category.assoc]
  exact congrArg (t.hom ≫ ·) simplicialObjectAugmentationIso_inl

set_option backward.isDefEq.respectTransparency false in
private theorem wideAugmentation_point :
    (uliftStdIso.{u+1,w} ⦋0⦌).inv ≫ lift.{u+1,w}.map (simplicialRightConePoint.app K.{u}) ≫
      wideAugmentationIso.{u,w}.hom = simplicialObjectAugmentationPoint := by
  let t := wideOrdinaryIso.{u,w}
  have hP : lift.{u+1,w}.map (simplicialRightConePoint.app K.{u}) ≫
      (uliftJoinStdIso.{u+1,w} K.{u} ⦋0⦌).hom =
        (uliftStdIso.{u+1,w} ⦋0⦌).hom ≫
          simplicialRightConePoint.app (lift.{u+1,w}.obj K.{u}) := liftJoinStdIso_inr K.{u} ⦋0⦌
  change _ ≫ _ ≫ (uliftJoinStdIso.{u+1,w} K.{u} ⦋0⦌).hom ≫
    simplicialRightConeFunctor.map t.hom ≫ simplicialObjectAugmentationIso.hom = _
  rw [← Category.assoc (lift.{u+1,w}.map _), hP]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← simplicialRightConePoint.naturality]
  change (𝟙 _ ≫ _) ≫ _ = _
  rw [Category.id_comp]
  exact simplicialObjectAugmentationIso_inr

set_option backward.isDefEq.respectTransparency false in
private theorem nativeZeroLeg_source :
    stdSimplex.δ (1 : Fin 2) ≫ nativeZeroLeg.{u} =
      (SSet.const (SSet.opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌))) :
        (Δ[0] : SSet.{u+1}) ⟶ K.{u}) ≫ simplicialRightConeDiagram.app K.{u} := by
  apply (cancel_mono simplicialObjectAugmentationIso.{u+1}.hom).1
  rw [Category.assoc]
  change stdSimplex.δ (1 : Fin 2) ≫ (liftedNerveEdgeHom _ ≫ augmentationChart.{u}.hom) = _
  rw [augmentationChart_edge]
  have hb : simplicialRightConeDiagram.app K.{u} ≫ simplicialObjectAugmentationIso.{u+1}.hom =
      simplicialObjectAugmentationInclusion := simplicialObjectAugmentationIso_inl
  rw [Category.assoc, hb]
  apply SSet.yonedaEquiv.injective
  exact ComposableArrows.ext₀ rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeZeroLeg_target :
    stdSimplex.δ (0 : Fin 2) ≫ nativeZeroLeg.{u} = simplicialRightConePoint.app K.{u} := by
  apply (cancel_mono simplicialObjectAugmentationIso.{u+1}.hom).1
  rw [Category.assoc]
  change stdSimplex.δ (0 : Fin 2) ≫ (liftedNerveEdgeHom _ ≫ augmentationChart.{u}.hom) = _
  rw [augmentationChart_edge]
  have hb : simplicialRightConePoint.app K.{u} ≫ simplicialObjectAugmentationIso.{u+1}.hom =
      simplicialObjectAugmentationPoint := simplicialObjectAugmentationIso_inr
  rw [hb]
  apply SSet.yonedaEquiv.injective
  exact ComposableArrows.ext₀ rfl

set_option backward.isDefEq.respectTransparency false in
private theorem wideAugmentation_edge :
    (uliftStdIso.{u+1,w} ⦋1⦌).inv ≫ lift.{u+1,w}.map nativeZeroLeg.{u} ≫
      wideAugmentationIso.{u,w}.hom =
      augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :
        (AsSmall.{max (u+1) w} AugmentedSimplexCategory)ᵒᵖ) := by
  let f := (uliftStdIso.{u+1,w} ⦋1⦌).inv ≫ lift.{u+1,w}.map nativeZeroLeg.{u} ≫ wideAugmentationIso.{u,w}.hom
  let v : (Δ[0] : SSet.{u+1}) ⟶ K.{u} :=
    SSet.const (SSet.opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))
  have hFace (i : Fin 2) :
      stdSimplex.δ i ≫ f = (uliftStdIso.{u+1,w} ⦋0⦌).inv ≫
        lift.{u+1,w}.map (stdSimplex.δ i ≫ nativeZeroLeg.{u}) ≫ wideAugmentationIso.{u,w}.hom := by
    have hd : stdSimplex.δ i ≫ (uliftStdIso.{u+1,w} ⦋1⦌).inv =
        (uliftStdIso.{u+1,w} ⦋0⦌).inv ≫ lift.{u+1,w}.map (stdSimplex.δ i) := rfl
    dsimp only [f]
    rw [← Category.assoc, hd, Functor.map_comp]
    simp only [Category.assoc]
  have hT : stdSimplex.δ (0 : Fin 2) ≫ f = simplicialObjectAugmentationPoint := by
    rw [hFace, nativeZeroLeg_target, wideAugmentation_point]
  have hS : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const
      (nerveEquiv.symm (op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :
        (AsSmall.{max (u+1) w} AugmentedSimplexCategory)ᵒᵖ)) := by
    rw [hFace, nativeZeroLeg_source]
    change _ ≫ lift.{u+1,w}.map (v ≫ simplicialRightConeDiagram.app _) ≫ _ = _
    rw [Functor.map_comp]
    have hb := wideAugmentation_base.{u,w}
    simp only [Category.assoc]
    change _ ≫ lift.{u+1,w}.map v ≫
      (lift.{u+1,w}.map (simplicialRightConeDiagram.app K.{u}) ≫ wideAugmentationIso.{u,w}.hom) = _
    rw [hb]
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl
  apply (SSet.yonedaEquiv (n := ⦋1⦌)).injective
  let t := SSet.yonedaEquiv f
  have ht : SSet.yonedaEquiv.symm t = f := Equiv.symm_apply_apply _ _
  have h₀ := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) hT
  have h₁ := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) hS
  rw [← ht, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
    simplicialObjectAugmentationPoint, SSet.yonedaEquiv_const] at h₀
  rw [← ht, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h₁
  change t = SSet.yonedaEquiv (augmentedEdgeToEmpty _)
  rw [augmentedEdgeToEmpty, Equiv.apply_symm_apply]
  have hs := congrArg (fun x : (augmentedSimplicialObjectIndex.{max (u+1) w}) _⦋0⦌ ↦ x.obj 0) h₁
  have htr : t.right = op (AsSmall.up.obj WithInitial.star) :=
    congrArg (fun x : (augmentedSimplicialObjectIndex.{max (u+1) w}) _⦋0⦌ ↦ x.obj 0) h₀
  exact ComposableArrows.ext₁ hs htr
    ((augmentedEmptyIsTerminal.ofIso (eqToIso htr.symm)).hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem nativeZeroLeg_cartesian
    (β : simplicialRightCone K.{u} ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})
    (h₀ : IsColimitDiagram (β ≫ arrowEndpoint spaces.{u} 0))
    (h₁ : IsColimitDiagram (β ≫ arrowEndpoint spaces.{u} 1))
    (hCart : IsCartesianTransformation (simplicialRightConeDiagram.app K.{u} ≫ β)) :
    IsCartesianEdge (arrowEndpoint spaces.{u} 1) (nativeZeroLeg.{u} ≫ β) := by
  let R := liftedOrdinaryRightConeIso OrdinalIndex.{u}
  let e := ordinaryIndexComparison.{u}
  let s := R.hom ≫ simplicialRightConeFunctor.map e.hom ≫ β
  have hEnds (j : Fin 2) (h : IsColimitDiagram (β ≫ arrowEndpoint spaces.{u} j)) :
      IsColimitDiagram (R.inv ≫ s ≫ arrowEndpoint spaces.{u} j) := by
    change IsColimitDiagram (R.inv ≫ (R.hom ≫ simplicialRightConeFunctor.map e.hom ≫ β) ≫ _)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).1 h
  have hBase : IsCartesianTransformation
      (Lift.map (nerveMap (OrdinaryRightCone.incl OrdinalIndex.{u})) ≫ s) := by
    change IsCartesianTransformation
      (Lift.map (nerveMap (OrdinaryRightCone.incl OrdinalIndex.{u})) ≫
        R.hom ≫ simplicialRightConeFunctor.map e.hom ≫ β)
    rw [← Category.assoc, liftedOrdinaryRightConeIso_base, ← Category.assoc,
      ← simplicialRightConeDiagram.naturality, Category.assoc, Functor.id_map]
    apply (isCartesianTransformation_iff_cartesianEdges _).2
    intro f
    exact (isCartesianTransformation_iff_cartesianEdges _).1 hCart (f ≫ e.hom)
  have h := isCartesianEdge_liftedNerveCocone_spaces s (hEnds 0 h₀) (hEnds 1 h₁) hBase degreeZero.{u}
  simpa only [s, nativeZeroLeg, R, e, Functor.mapIso_hom, Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem isCechNerve_liftedSpaces_of_realization
    {U : SimplicialObjectIn (PresheafAmbient.ambientLift.{u,w}.obj spaces.{u})} {W : AugmentedSimplicialObjectIn (PresheafAmbient.ambientLift.{u,w}.obj spaces.{u})}
    (hW : IsGeometricRealization U W) (hU : IsGroupoidObject U) : IsCechNerve W := by
  let D := (PresheafAmbient.ambientLift.{u,w}.obj spaces.{u})
  let V := lift.{u+1,w}
  let : D.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let a := uliftJoinStdIso.{u+1,w} K.{u} ⦋0⦌
  let b := wideAugmentationIso.{u,w}
  let q := simplicialRightConeFunctor.map wideOrdinaryIso.{u,w}.hom ≫
    simplicialObjectAugmentationIso.hom ≫ W.decalageTransformation
  let : IsIso (liftArrows.{u+1,w} spaces.{u}) := isIso_liftArrows spaces.{u}
  let i := asIso (liftArrows.{u+1,w} spaces.{u})
  let β := descendCone.{u+1,w} (q ≫ i.inv)
  have hβ : IndAmbient.liftCone.{u+1,w} β ≫ i.hom = q := by
    change IndAmbient.liftCone.{u+1,w} (descendCone.{u+1,w} (q ≫ i.inv)) ≫ i.hom = q
    rw [liftCone_descendCone, Category.assoc, i.inv_hom_id, Category.comp_id]
  have hEnd (j : Fin 2) : IndAmbient.liftCone.{u+1,w} (β ≫ arrowEndpoint spaces.{u} j) =
      q ≫ arrowEndpoint D j := by
    rw [← hβ, Category.assoc]
    change _ = IndAmbient.liftCone.{u+1,w} β ≫ liftArrows.{u+1,w} spaces.{u} ≫
      arrowEndpoint (lift.{u+1,w}.obj spaces.{u}) j
    rw [liftArrows_endpoint]
    unfold IndAmbient.liftCone
    rw [Category.assoc, Functor.map_comp]
  have hNative₀ : IsColimitDiagram (β ≫ arrowEndpoint spaces.{u} 0) := by
    apply (isColimitDiagram_liftCone_iff _).1
    rw [hEnd]
    change IsColimitDiagram (simplicialRightConeFunctor.map wideOrdinaryIso.{u,w}.hom ≫
      simplicialObjectAugmentationIso.hom ≫ W.decalageTransformation ≫ arrowEndpoint D 0)
    rw [W.decalageTransformation_comp_arrowEndpoint_zero]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso wideOrdinaryIso.{u,w}.hom) _).1
      W.isGeometricRealization_decalage.2
  have hNative₁ : IsColimitDiagram (β ≫ arrowEndpoint spaces.{u} 1) := by
    apply (isColimitDiagram_liftCone_iff _).1
    rw [hEnd]
    change IsColimitDiagram (simplicialRightConeFunctor.map wideOrdinaryIso.{u,w}.hom ≫
      simplicialObjectAugmentationIso.hom ≫ W.decalageTransformation ≫ arrowEndpoint D 1)
    rw [W.decalageTransformation_comp_arrowEndpoint_one]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso wideOrdinaryIso.{u,w}.hom) _).1 hW.2
  have hWideBase : IsCartesianTransformation
      (simplicialRightConeDiagram.app (V.obj K.{u}) ≫ q) := by
    change IsCartesianTransformation (simplicialRightConeDiagram.app _ ≫
      simplicialRightConeFunctor.map wideOrdinaryIso.{u,w}.hom ≫
      simplicialObjectAugmentationIso.hom ≫ W.decalageTransformation)
    have hb : simplicialRightConeDiagram.app K'.{max (u+1) w} ≫
        simplicialObjectAugmentationIso.{max (u+1) w}.hom =
          simplicialObjectAugmentationInclusion := simplicialObjectAugmentationIso_inl
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, ← Category.assoc (simplicialRightConeDiagram.app _), hb,
      W.decalageTransformation_restrict]
    apply (isCartesianTransformation_iff_cartesianEdges _).2
    intro f
    exact (isCartesianTransformation_iff_cartesianEdges _).1
      (SimplicialObjectIn.isCartesianTransformation_terminalShift (hW.1.symm ▸ hU))
        (f ≫ wideOrdinaryIso.hom)
  have hNativeBase : IsCartesianTransformation (simplicialRightConeDiagram.app K.{u} ≫ β) := by
    apply (isCartesianTransformation_iff_cartesianEdges _).2
    intro f
    let f' := (uliftStdIso.{u+1,w} ⦋1⦌).inv ≫ V.map f
    have hIncl : V.map (simplicialRightConeDiagram.app K.{u}) ≫ a.hom =
        simplicialRightConeDiagram.app (V.obj K.{u}) := uliftJoinStdIso_inl K.{u} ⦋0⦌
    have hEq : f' ≫ simplicialRightConeDiagram.app (V.obj K.{u}) ≫ q =
        (uliftStdIso.{u+1,w} ⦋1⦌).inv ≫
          V.map (f ≫ simplicialRightConeDiagram.app K.{u} ≫ β) ≫ i.hom := by
      rw [← hIncl, ← hβ]
      unfold IndAmbient.liftCone
      simp only [a, V, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp, f']
    apply cartesian_arrow_of_ulift (f ≫ simplicialRightConeDiagram.app K.{u} ≫ β)
    rw [← show i.hom = liftArrows spaces.{u} from rfl, ← hEq]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 hWideBase f'
  have h := cartesian_arrow_ulift (nativeZeroLeg.{u} ≫ β)
    (nativeZeroLeg_cartesian β hNative₀ hNative₁ hNativeBase)
  have hEq : (uliftStdIso.{u+1,w} ⦋1⦌).inv ≫ V.map (nativeZeroLeg.{u} ≫ β) ≫ i.hom =
      augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫ W.decalageTransformation := by
    rw [Functor.map_comp, ← wideAugmentation_edge.{u,w}]
    simp only [Category.assoc]
    have hR : a.hom ≫ q = b.hom ≫ W.decalageTransformation := Category.assoc _ _ _
    rw [← hR, ← hβ]
    unfold IndAmbient.liftCone
    simp only [a, V, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← show i.hom = liftArrows spaces.{u} from rfl, hEq] at h
  exact (isCechNerve_iff W).2 ⟨hW.1.symm ▸ hU, (W.isCartesianEdge_decalage_augmentation_iff).1 h⟩

/-- The ambient universe changes without changing the spaces that are the
values of the original presheaves. Groupoid objects in that lifted category
are effective. -/
theorem isEffectiveGroupoid_ambientLift_spaces
    (U : SimplicialObjectIn (PresheafAmbient.ambientLift.{u,w}.obj spaces.{u}))
    (hU : IsGroupoidObject U) : IsEffectiveGroupoid U := by
  let D := (PresheafAmbient.ambientLift.{u,w}.obj spaces.{u})
  let K := (simplexCategoryNerve.{max (u+1) w}).op
  let : FunctorToTypes.Small.{u} K := by
    rintro ⟨⟨n⟩⟩
    change Small.{u} (ComposableArrows (AsSmall.{max (u+1) w} SimplexCategory) n)
    apply small_of_injective.{u} (f := fun t : ComposableArrows (AsSmall.{max (u+1) w} SimplexCategory) n ↦
      t ⋙ (AsSmall.down : AsSmall.{max (u+1) w} SimplexCategory ⥤ SimplexCategory))
    intro a b hab
    exact congrArg (· ⋙ (AsSmall.up : SimplexCategory ⥤ AsSmall.{max (u+1) w} SimplexCategory)) hab
  obtain ⟨q, hq, hc⟩ := smallColimits_liftedSpaces.{u,w} (K := K) U
  let W := (augmentedSimplicialObjectConeEquiv D).symm q
  have hWq : augmentedSimplicialObjectConeEquiv D W = q := Equiv.apply_symm_apply _ _
  have hW : IsGeometricRealization U W := by
    refine ⟨?_, hWq.symm ▸ hc⟩
    rw [← augmentedSimplicialObjectConeEquiv_inl, hWq]
    exact hq
  exact ⟨W, hW, isCechNerve_liftedSpaces_of_realization hW hU⟩

end
end HigherToposTheory
