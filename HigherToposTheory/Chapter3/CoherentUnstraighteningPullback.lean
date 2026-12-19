module

public import HigherToposTheory.Chapter3.RelativeNerveIndexRestriction
import all HigherToposTheory.Chapter3.RelativeNerveIndexRestriction
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import HigherToposTheory.Chapter2.OvercategoryChange

/-!
# Pullbacks of coherent unstraightening along ordinary nerves

With the old-base map and apex specified, an enriched map from a
one-apex correspondence is determined by its forward Hom maps.
For ordinary reindexing these are exactly the same simplicial maps,
so each probe into the coherent unstraightening has a unique lift.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion reverseHomIsInitial)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

private abbrev MarkedCorrespondenceMaps {A B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf A) (R : SimplicialPresheaf B) (g : A ⟶ B) :=
  {f : asSCat P ⟶ asSCat R // inclusion P ≫ f = g ≫ inclusion R ∧ f.obj (apex P) = apex R}

private abbrev markedOldObj {A B : SmallSimplicialCategory.{u}}
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf B} {g : A ⟶ B}
    (f : MarkedCorrespondenceMaps P R g) (x : A) :
    f.val.obj (old P x) = old R (g.obj x) :=
  congrArg (fun k : A ⟶ asSCat R ↦ k.obj x) f.property.1

private abbrev markedForward {A B : SmallSimplicialCategory.{u}}
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf B} {g : A ⟶ B}
    (f : MarkedCorrespondenceMaps P R g) (x : A) : P.value x ⟶ R.value (g.obj x) :=
  homMap f.val (markedOldObj f x) f.property.2

set_option backward.isDefEq.respectTransparency false in
private theorem markedForward_action {A B : SmallSimplicialCategory.{u}}
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf B} {g : A ⟶ B}
    (f : MarkedCorrespondenceMaps P R g) (x y : A) :
    P.action x y ≫ markedForward f x =
      (g.map x y ⊗ₘ markedForward f y) ≫ R.action (g.obj x) (g.obj y) := by
  have h := homPresheafComparison_action g (inclusion P) (inclusion R)
    f.val f.property.1 (apex P) (apex R) f.property.2 x y
  simpa only [correspondenceHomPresheaf_action] using h

set_option backward.isDefEq.respectTransparency false in
private theorem markedCorrespondenceMaps_ext {A B : SmallSimplicialCategory.{u}}
    {P : SimplicialPresheaf A} {R : SimplicialPresheaf B} {g : A ⟶ B}
    {f k : MarkedCorrespondenceMaps P R g} (hm : ∀ x, markedForward f x = markedForward k x) : f = k := by
  apply Subtype.ext
  let e : ∀ x : asSCat P, f.val.obj x = k.val.obj x := fun x ↦ match x with
    | .some a => (markedOldObj f a).trans (markedOldObj k a).symm
    | .none => f.property.2.trans k.property.2.symm
  refine EnrichedFunctor.ext SSet.{u} e fun x y ↦ ?_
  cases x <;> cases y
  case some.some x y =>
    have h := homMap_congr_functor (f.property.1.trans k.property.1.symm)
      (x := x) (y := y) (e (old P x)) (e (old P y)) rfl rfl
    change (𝟙 _ ≫ f.val.map (old P x) (old P y)) ≫ eqToHom _ =
      (𝟙 _ ≫ k.val.map (old P x) (old P y)) ≫ 𝟙 _ at h
    simpa only [Category.id_comp, eqToHom_refl, Category.comp_id] using h
  case some.none x =>
    exact homMap_cancel_transport (e (old P x)) (e (apex P)) (markedOldObj k x) k.property.2 (hm x)
  case none.some y =>
    exact (reverseHomIsInitial P y).hom_ext _ _
  case none.none =>
    have ht : IsTerminal (k.val.obj (apex P) ⟶[SSet.{u}] k.val.obj (apex P)) :=
      k.property.2.symm ▸ CartesianMonoidalCategory.isTerminalTensorUnit
    exact ht.hom_ext _ _

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

private def postcomposeMarked (Q : D ⥤ C) {F : C ⥤ SSet.{u}}
    {A : SmallSimplicialCategory.{u}} {P : SimplicialPresheaf A} {g : A ⟶ OrdinaryOppositeBase D}
    (f : MarkedCorrespondenceMaps P (ordinaryOppositePresheaf (Q ⋙ F)) g) :
    MarkedCorrespondenceMaps P (ordinaryOppositePresheaf F) (g ≫ oppositeIndexMap Q) :=
  ⟨f.val ≫ ordinaryOppositeCorrespondenceReindex Q F, by
    rw [← Category.assoc, f.property.1, Category.assoc, ordinaryOppositeCorrespondenceReindex_inclusion,
      ← Category.assoc],
    congrArg (ordinaryOppositeCorrespondenceReindex Q F).obj f.property.2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem postcomposeMarked_forward (Q : D ⥤ C) {F : C ⥤ SSet.{u}}
    {A : SmallSimplicialCategory.{u}} {P : SimplicialPresheaf A} {g : A ⟶ OrdinaryOppositeBase D}
    (f : MarkedCorrespondenceMaps P (ordinaryOppositePresheaf (Q ⋙ F)) g) (x : A) :
    markedForward (postcomposeMarked Q f) x = markedForward f x := by
  have h := homMap_comp (F := f.val) (G := ordinaryOppositeCorrespondenceReindex Q F)
    (H := (postcomposeMarked Q f).val) rfl (markedOldObj f x) f.property.2 rfl rfl
    (markedOldObj (postcomposeMarked Q f) x) (postcomposeMarked Q f).property.2
  exact h.symm.trans (by
    change markedForward f x ≫ (𝟙 _ ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
private def liftMarked (Q : D ⥤ C) {F : C ⥤ SSet.{u}}
    {A : SmallSimplicialCategory.{u}} {P : SimplicialPresheaf A} {g : A ⟶ OrdinaryOppositeBase D}
    (f : MarkedCorrespondenceMaps P (ordinaryOppositePresheaf F) (g ≫ oppositeIndexMap Q)) :
    MarkedCorrespondenceMaps P (ordinaryOppositePresheaf (Q ⋙ F)) g := by
  let m (x : A) : P.value x ⟶ (ordinaryOppositePresheaf (Q ⋙ F)).value (g.obj x) := markedForward f x
  have hm (x y : A) : P.action x y ≫ m x =
      (g.map x y ⊗ₘ m y) ≫ (ordinaryOppositePresheaf (Q ⋙ F)).action (g.obj x) (g.obj y) := by
    have h := markedForward_action f x y
    have hr := reindex_action Q F (g.obj x) (g.obj y)
    rw [Category.comp_id] at hr
    rw [hr, ← Category.assoc, tensorHom_comp_tensorHom]
    exact h.trans (congrArg (fun k : P.value y ⟶ (ordinaryOppositePresheaf (Q ⋙ F)).value (g.obj y) ↦
      ((g ≫ oppositeIndexMap Q).map x y ⊗ₘ k) ≫
        (ordinaryOppositePresheaf F).action ((g ≫ oppositeIndexMap Q).obj x) ((g ≫ oppositeIndexMap Q).obj y))
      (Category.comp_id (m y)).symm)
  exact ⟨correspondenceMapAlong g m hm, correspondenceMapAlong_inclusion _ _ _, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem liftMarked_forward (Q : D ⥤ C) {F : C ⥤ SSet.{u}}
    {A : SmallSimplicialCategory.{u}} {P : SimplicialPresheaf A} {g : A ⟶ OrdinaryOppositeBase D}
    (f : MarkedCorrespondenceMaps P (ordinaryOppositePresheaf F) (g ≫ oppositeIndexMap Q)) (x : A) :
    markedForward (liftMarked Q f) x = markedForward f x := by
  change markedForward f x ≫ 𝟙 _ = _
  exact Category.comp_id _

private theorem postcomposeMarked_bijective (Q : D ⥤ C) {F : C ⥤ SSet.{u}}
    {A : SmallSimplicialCategory.{u}} {P : SimplicialPresheaf A} (g : A ⟶ OrdinaryOppositeBase D) :
    Function.Bijective (postcomposeMarked (F := F) (P := P) (g := g) Q) := by
  constructor
  · intro f k h
    apply markedCorrespondenceMaps_ext
    intro x
    exact (postcomposeMarked_forward Q f x).symm.trans
      ((congrArg (fun t ↦ markedForward t x) h).trans (postcomposeMarked_forward Q k x))
  · intro f
    refine ⟨liftMarked Q f, markedCorrespondenceMaps_ext fun x ↦ ?_⟩
    exact (postcomposeMarked_forward Q (liftMarked Q f) x).trans (liftMarked_forward Q f x)

private abbrev SliceProbes {X : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (R : SimplicialPresheaf B) (g : coherentRealization.obj X ⟶ B) :=
  {z : X ⟶ simplicialOvercategory (coherentUnstraighteningNervePoint (D := asSCat R) (apex R)) //
    z ≫ simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (D := asSCat R) (apex R)) =
      (coherentRealizationAdjunction.homEquiv _ _) (g ≫ inclusion R)}

set_option backward.isDefEq.respectTransparency false in
private def sliceProbeJoinEquiv {X : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (R : SimplicialPresheaf B) (g : coherentRealization.obj X ⟶ B) :
    SliceProbes R g ≃ unstraighteningJoinExtensions (𝟙 X) (g ≫ inclusion R) (apex R) where
  toFun z :=
    ⟨(simplicialOvercategoryHomEquiv _ X z.val).val, by
      rw [← simplicialOvercategoryProjection_homEquiv, z.property, Category.id_comp],
      (simplicialOvercategoryHomEquiv _ X z.val).property⟩
  invFun k :=
    ⟨(simplicialOvercategoryHomEquiv _ X).symm ⟨k.val, k.property.2⟩, by
      rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      exact k.property.1.trans (Category.id_comp _)⟩
  left_inv z := Subtype.ext ((simplicialOvercategoryHomEquiv _ X).symm_apply_apply z.val)
  right_inv k := by
    let e := simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint (D := asSCat R) (apex R)) X
    apply Subtype.ext
    change (e (e.symm ⟨k.val, k.property.2⟩)).val = k.val
    exact congrArg Subtype.val (e.apply_symm_apply ⟨k.val, k.property.2⟩)

set_option backward.isDefEq.respectTransparency false in
private def realizedJoinMarkedEquiv {X : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (R : SimplicialPresheaf B) (g : coherentRealization.obj X ⟶ B) :
    {k : realizedJoin X ⟶ asSCat R //
      joinOld X ≫ k = coherentRealization.map (𝟙 X) ≫ (g ≫ inclusion R) ∧
        k.obj (coherentConeVertex X) = apex R} ≃ MarkedCorrespondenceMaps (joinHomPresheaf X) R g where
  toFun k :=
    ⟨(joinEvaluationIso X).hom ≫ k.val, by
      have h := enrichedHomPresheafEvaluation_inclusion (joinOld X) (coherentConeVertex X)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k.val) h).trans
        (k.property.1.trans ((congrArg (· ≫ (g ≫ inclusion R))
          (coherentRealization.map_id X)).trans (Category.id_comp _)))),
      k.property.2⟩
  invFun k :=
    ⟨(joinEvaluationIso X).inv ≫ k.val, by
      rw [← Category.assoc, joinOld_joinEvaluationInv, k.property.1,
        CategoryTheory.Functor.map_id, Category.id_comp],
      (congrArg k.val.obj (joinEvaluationInv_apex X)).trans k.property.2⟩
  left_inv k := Subtype.ext (Iso.inv_hom_id_assoc _ _)
  right_inv k := Subtype.ext (Iso.hom_inv_id_assoc _ _)

private def sliceProbeMarkedEquiv {X : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (R : SimplicialPresheaf B) (g : coherentRealization.obj X ⟶ B) :
    SliceProbes R g ≃ MarkedCorrespondenceMaps (joinHomPresheaf X) R g :=
  (sliceProbeJoinEquiv R g).trans ((coherentJoinAdjointEquiv (𝟙 X) (g ≫ inclusion R) (apex R)).trans
    (realizedJoinMarkedEquiv R g))

set_option backward.isDefEq.respectTransparency false in
private def postcomposeSliceProbe {X : SSet.{u}} (Q : D ⥤ C) {F : C ⥤ SSet.{u}}
    {g : coherentRealization.obj X ⟶ OrdinaryOppositeBase D}
    (z : SliceProbes (ordinaryOppositePresheaf (Q ⋙ F)) g) :
    SliceProbes (ordinaryOppositePresheaf F) (g ≫ oppositeIndexMap Q) :=
  ⟨z.val ≫ sliceReindex Q F, by
    rw [Category.assoc, sliceReindex_projection, ← Category.assoc, z.property,
      ← Adjunction.homEquiv_naturality_right, Category.assoc, ordinaryOppositeCorrespondenceReindex_inclusion,
      ← Category.assoc]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem postcomposeSliceProbe_marked {X : SSet.{u}} (Q : D ⥤ C) {F : C ⥤ SSet.{u}}
    {g : coherentRealization.obj X ⟶ OrdinaryOppositeBase D}
    (z : SliceProbes (ordinaryOppositePresheaf (Q ⋙ F)) g) :
    sliceProbeMarkedEquiv _ _ (postcomposeSliceProbe Q z) =
      postcomposeMarked Q (sliceProbeMarkedEquiv _ _ z) := by
  apply Subtype.ext
  change (joinEvaluationIso X).hom ≫
    (coherentRealizationAdjunction.homEquiv _ _).symm
      (simplicialOvercategoryHomEquiv _ X (z.val ≫ sliceReindex Q F)).val =
    ((joinEvaluationIso X).hom ≫ (coherentRealizationAdjunction.homEquiv _ _).symm
      (simplicialOvercategoryHomEquiv _ X z.val).val) ≫ ordinaryOppositeCorrespondenceReindex Q F
  rw [sliceReindex_probe, Adjunction.homEquiv_naturality_right_symm, Category.assoc]

private theorem postcomposeSliceProbe_bijective {X : SSet.{u}} (Q : D ⥤ C) (F : C ⥤ SSet.{u})
    (g : coherentRealization.obj X ⟶ OrdinaryOppositeBase D) :
    Function.Bijective (postcomposeSliceProbe (F := F) (g := g) Q) := by
  have h := (postcomposeMarked_bijective (F := F) (P := joinHomPresheaf X) Q g).comp
    (sliceProbeMarkedEquiv _ g).bijective
  have he : (sliceProbeMarkedEquiv _ (g ≫ oppositeIndexMap Q)).symm ∘
      (postcomposeMarked Q ∘ sliceProbeMarkedEquiv _ g) = postcomposeSliceProbe (F := F) (g := g) Q := by
    funext z
    exact (Equiv.symm_apply_eq _).2 (postcomposeSliceProbe_marked Q z).symm
  rw [← he]
  exact (sliceProbeMarkedEquiv _ (g ≫ oppositeIndexMap Q)).symm.bijective.comp h

set_option backward.isDefEq.respectTransparency false in
private theorem existsUnique_sliceReindex_lift {X : SSet.{u}} (Q : D ⥤ C) (F : C ⥤ SSet.{u})
    (a : X ⟶ (nerve D).op) (v : X ⟶ simplicialOvercategory (apexPoint F))
    (hv : v ≫ simplicialOvercategoryProjection (apexPoint F) =
      a ≫ opFunctor.map (nerveMap Q) ≫ baseLabelMap F) :
    ∃! z : X ⟶ simplicialOvercategory (apexPoint (Q ⋙ F)), z ≫ sliceReindex Q F = v ∧
      z ≫ simplicialOvercategoryProjection (apexPoint (Q ⋙ F)) = a ≫ baseLabelMap (Q ⋙ F) := by
  let g := coherentRealization.map a ≫ ordinaryOppositeAugmentation D
  have hD : (coherentRealizationAdjunction.homEquiv _ _) (g ≫ inclusion (ordinaryOppositePresheaf (Q ⋙ F))) =
      a ≫ baseLabelMap (Q ⋙ F) := by
    change (coherentRealizationAdjunction.homEquiv _ _)
      ((coherentRealization.map a ≫ ordinaryOppositeAugmentation D) ≫ inclusion (ordinaryOppositePresheaf (Q ⋙ F))) = _
    rw [Category.assoc, Adjunction.homEquiv_naturality_left]
  have hC : (coherentRealizationAdjunction.homEquiv _ _)
      ((g ≫ oppositeIndexMap Q) ≫ inclusion (ordinaryOppositePresheaf F)) =
      a ≫ opFunctor.map (nerveMap Q) ≫ baseLabelMap F := by
    rw [Category.assoc, ← ordinaryOppositeCorrespondenceReindex_inclusion, ← Category.assoc,
      Adjunction.homEquiv_naturality_right, hD, Category.assoc, baseLabelMap_reindex]
  let y : SliceProbes (ordinaryOppositePresheaf F) (g ≫ oppositeIndexMap Q) := ⟨v, hv.trans hC.symm⟩
  obtain ⟨z, hz⟩ := (postcomposeSliceProbe_bijective Q F g).2 y
  have h₁ : z.val ≫ sliceReindex Q F = v := congrArg Subtype.val hz
  refine ⟨z.val, ⟨h₁, z.property.trans hD⟩, fun u hu ↦ ?_⟩
  let w : SliceProbes (ordinaryOppositePresheaf (Q ⋙ F)) g := ⟨u, hu.2.trans hD.symm⟩
  exact congrArg Subtype.val ((postcomposeSliceProbe_bijective Q F g).1
    (Subtype.ext (hu.1.trans h₁.symm) : postcomposeSliceProbe Q w = postcomposeSliceProbe Q z))

private abbrev unstraighteningSliceFst (F : C ⥤ SSet.{u}) :
    (ordinaryOppositeUnstraightening F).left ⟶ simplicialOvercategory (apexPoint F) :=
  pullback.fst _ (baseLabelMap F)

private theorem unstraighteningSliceFst_projection (F : C ⥤ SSet.{u}) :
    unstraighteningSliceFst F ≫ simplicialOvercategoryProjection (apexPoint F) =
      (ordinaryOppositeUnstraightening F).hom ≫ baseLabelMap F :=
  pullback.condition

@[reassoc]
private theorem ordinaryOppositeUnstraighteningReindex_fst (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    ordinaryOppositeUnstraighteningReindex Q F ≫ unstraighteningSliceFst F =
      unstraighteningSliceFst (Q ⋙ F) ≫ sliceReindex Q F :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem existsUnique_unstraighteningReindex_lift {X : SSet.{u}} (Q : D ⥤ C) (F : C ⥤ SSet.{u})
    (a : X ⟶ (nerve D).op) (v : X ⟶ (ordinaryOppositeUnstraightening F).left)
    (hv : v ≫ (ordinaryOppositeUnstraightening F).hom = a ≫ opFunctor.map (nerveMap Q)) :
    ∃! z : X ⟶ (ordinaryOppositeUnstraightening (Q ⋙ F)).left,
      z ≫ ordinaryOppositeUnstraighteningReindex Q F = v ∧
        z ≫ (ordinaryOppositeUnstraightening (Q ⋙ F)).hom = a := by
  have h := existsUnique_sliceReindex_lift Q F a (v ≫ unstraighteningSliceFst F) (by
    rw [Category.assoc, unstraighteningSliceFst_projection, ← Category.assoc, hv, Category.assoc])
  obtain ⟨z, hz, hu⟩ := h
  let m : X ⟶ (ordinaryOppositeUnstraightening (Q ⋙ F)).left := pullback.lift z a hz.2
  have hm₁ : m ≫ unstraighteningSliceFst (Q ⋙ F) = z := pullback.lift_fst _ _ _
  have hm₂ : m ≫ (ordinaryOppositeUnstraightening (Q ⋙ F)).hom = a := pullback.lift_snd _ _ _
  refine ⟨m, ⟨?_, hm₂⟩, ?_⟩
  · apply pullback.hom_ext
    · change (m ≫ ordinaryOppositeUnstraighteningReindex Q F) ≫ unstraighteningSliceFst F =
        v ≫ unstraighteningSliceFst F
      rw [Category.assoc, ordinaryOppositeUnstraighteningReindex_fst, ← Category.assoc, hm₁, hz.1]
    · change (m ≫ ordinaryOppositeUnstraighteningReindex Q F) ≫ (ordinaryOppositeUnstraightening F).hom =
        v ≫ (ordinaryOppositeUnstraightening F).hom
      rw [Category.assoc, ordinaryOppositeUnstraighteningReindex_projection, ← Category.assoc, hm₂, hv]
  · intro k hk
    apply pullback.hom_ext
    · change k ≫ unstraighteningSliceFst (Q ⋙ F) = m ≫ unstraighteningSliceFst (Q ⋙ F)
      rw [hm₁]
      apply hu
      constructor
      · rw [Category.assoc, ← ordinaryOppositeUnstraighteningReindex_fst, ← Category.assoc, hk.1]
      · rw [Category.assoc, unstraighteningSliceFst_projection, ← Category.assoc, hk.2]
    · exact hk.2.trans hm₂.symm

/-- The original map on coherent unstraightening presents the actual
pullback along the opposite nerve of the indexing functor. -/
theorem isPullback_ordinaryOppositeUnstraighteningReindex (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    IsPullback (ordinaryOppositeUnstraighteningReindex Q F) (ordinaryOppositeUnstraightening (Q ⋙ F)).hom
      (ordinaryOppositeUnstraightening F).hom (opFunctor.map (nerveMap Q)) := by
  let h (s : PullbackCone (ordinaryOppositeUnstraightening F).hom (opFunctor.map (nerveMap Q))) :=
    existsUnique_unstraighteningReindex_lift Q F s.snd s.fst s.condition
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (ordinaryOppositeUnstraighteningReindex_projection Q F) (fun s ↦ (h s).choose)
    (fun s ↦ (h s).choose_spec.1.1) (fun s ↦ (h s).choose_spec.1.2)
    (fun s m h₁ h₂ ↦ (h s).choose_spec.2 m ⟨h₁, h₂⟩))

end

end HigherToposTheory.RelativeNerve
