module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentPushout
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentWeakCore
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedAddObject

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

set_option backward.isDefEq.respectTransparency false
attribute [local instance] enrichedCategory

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorLeft K) :=
  preservesSmallestColimits_of_preservesColimits (tensorLeft K)

noncomputable section

variable {S T : V} {C D : EnrichedCat.{w,u,w} V}
    (i : S ⟶ T) (p : walkingArrow S ⟶ C) (f : C ⟶ D)

theorem compareAttachment_old :
    attachmentOld i p ≫ compareAttachment i p f = f ≫ attachmentOld i (p ≫ f) :=
  by
    refine EnrichedFunctor.ext V
      (F := attachmentOld i p ≫ compareAttachment i p f)
      (G := f ≫ attachmentOld i (p ≫ f)) (fun _ => rfl) ?_
    intro x y
    change (_ ≫ _) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact oldHom_liftRow (comparisonTarget i p f) _ (comparisonGenerator_restrict i p f) x y

theorem compareAttachment_new :
    attachmentNew i p ≫ compareAttachment i p f = attachmentNew i (p ≫ f) :=
  by
    refine WalkingArrow.ext T (F := attachmentNew i p ≫ compareAttachment i p f)
      (G := attachmentNew i (p ≫ f)) rfl rfl ?_
    change (_ ≫ _) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact generator_liftRow (comparisonTarget i p f) _ (comparisonGenerator_restrict i p f)

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]
  (allCofibrant : ∀ K : V, IsCofibrant K)
  (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom → Cofibration (P □ Q).hom)
  [Cofibration i]

include allCofibrant productCof in
theorem walkingArrow_preservesWeakEquivalencesAfterPushout :
    HigherToposTheory.preservesWeakEquivalencesAfterPushout
      (enrichedWeakEquivalences.{w,w,u} V) (walkingArrowMap.{w,w,u} i) := by
  intro C C' D D' a b j f f' j' s t hf
  let p := attachment_isPushout i a
  let q := attachment_isPushout i (a ≫ f)
  let sq := s.paste_vert t
  let e := s.isoIsPushout _ _ p
  let e' := sq.isoIsPushout _ _ q
  have eb : b ≫ e.hom = attachmentNew i a := IsPushout.inl_isoIsPushout_hom _ _ s p
  have ej : j ≫ e.hom = attachmentOld i a := IsPushout.inr_isoIsPushout_hom _ _ s p
  have eb' : (b ≫ f') ≫ e'.hom = attachmentNew i (a ≫ f) :=
    IsPushout.inl_isoIsPushout_hom _ _ sq q
  have ej' : j' ≫ e'.hom = attachmentOld i (a ≫ f) :=
    IsPushout.inr_isoIsPushout_hom _ _ sq q
  have hc : f' ≫ e'.hom = e.hom ≫ compareAttachment i a f := by
    apply s.hom_ext
    · rw [← Category.assoc, eb', ← Category.assoc, eb, compareAttachment_new]
    · rw [← Category.assoc, t.w, Category.assoc, ej', ← Category.assoc, ej, compareAttachment_old]
  have : IsIso e.hom := e.isIso_hom
  have : IsIso e'.hom := e'.isIso_hom
  exact (cancel_right_of_respectsIso (enrichedWeakEquivalences V) _ _).mp
    (hc.symm ▸ RespectsIso.precomp _ _ _ (compareAttachment_weak i a f allCofibrant productCof hf))

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
