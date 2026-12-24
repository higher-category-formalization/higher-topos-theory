module

public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEnrichedAction
import Mathlib.Logic.Small.Set

public section

open CategoryTheory MonoidalCategory Limits SSet

universe u v

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

@[ext] private structure FullEnrichment {α : Type u} {β : Type v} (val : α → β) where
  as : α

private instance fullEnrichment {α : Type u} {β : Type v} [EnrichedCategory SSet.{u} β]
    (val : α → β) : EnrichedCategory SSet.{u} (FullEnrichment val) where
  Hom x y := val x.as ⟶[SSet.{u}] val y.as
  id x := eId SSet.{u} (val x.as)
  comp x y z := eComp SSet.{u} (val x.as) (val y.as) (val z.as)
  id_comp x y := EnrichedCategory.id_comp (val x.as) (val y.as)
  comp_id x y := EnrichedCategory.comp_id (val x.as) (val y.as)
  assoc x y z w := EnrichedCategory.assoc (val x.as) (val y.as) (val z.as) (val w.as)

private def fullEnrichmentInclusion {α : Type u} {β : Type v} [EnrichedCategory SSet.{u} β]
    (val : α → β) : EnrichedFunctor SSet.{u} (FullEnrichment val) β where
  obj x := val x.as
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    let p := eComp SSet.{u} (val x.as) (val y.as) (val z.as)
    change p ≫ 𝟙 _ = ((𝟙 (val x.as ⟶[SSet.{u}] val y.as)) ⊗ₘ 𝟙 (val y.as ⟶[SSet.{u}] val z.as)) ≫ p
    rw [tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]

private theorem transportEnrichedId {α : Type u} {β : Type v}
    [EnrichedCategory SSet.{u} α] [EnrichedCategory SSet.{u} β]
    (F : EnrichedFunctor SSet.{u} α β) (x : α) (Y : β) (h : F.obj x = Y) :
    eId SSet.{u} x ≫ F.map x x ≫ eqToHom (by rw [h]) = eId SSet.{u} Y := by
  subst Y
  rw [eqToHom_refl, Category.comp_id, F.map_id]

private theorem transportEnrichedComp {α : Type u} {β : Type v}
    [EnrichedCategory SSet.{u} α] [EnrichedCategory SSet.{u} β]
    (F : EnrichedFunctor SSet.{u} α β) (x y z : α) (X Y Z : β)
    (hx : F.obj x = X) (hy : F.obj y = Y) (hz : F.obj z = Z) :
    eComp SSet.{u} x y z ≫ F.map x z ≫ eqToHom (by rw [hx, hz]) =
      ((F.map x y ≫ eqToHom (by rw [hx, hy])) ⊗ₘ (F.map y z ≫ eqToHom (by rw [hy, hz]))) ≫
        eComp SSet.{u} X Y Z := by
  subst X Y Z
  simp only [eqToHom_refl, Category.comp_id, F.map_comp]

private def factorEnrichedThroughFull {α γ : Type u} {β : Type v}
    [EnrichedCategory SSet.{u} γ] [EnrichedCategory SSet.{u} β]
    (val : α → β) (F : EnrichedFunctor SSet.{u} γ β)
    (f : γ → α) (h : ∀ x, F.obj x = val (f x)) :
    EnrichedFunctor SSet.{u} γ (FullEnrichment val) where
  obj x := ⟨f x⟩
  map x y := F.map x y ≫ eqToHom (by change _ = (val (f x) ⟶[SSet.{u}] val (f y)); rw [h, h])
  map_id x := transportEnrichedId F x (val (f x)) (h x)
  map_comp x y z := transportEnrichedComp F x y z (val (f x)) (val (f y)) (val (f z)) (h x) (h y) (h z)

private theorem factorEnrichedThroughFull_inclusion {α γ : Type u} {β : Type v}
    [EnrichedCategory SSet.{u} γ] [EnrichedCategory SSet.{u} β]
    (val : α → β) (F : EnrichedFunctor SSet.{u} γ β)
    (f : γ → α) (h : ∀ x, F.obj x = val (f x)) :
    (factorEnrichedThroughFull val F f h).comp SSet.{u} (fullEnrichmentInclusion val) = F := by
  refine EnrichedFunctor.ext _ (fun x ↦ (h x).symm) (fun x y ↦ ?_)
  change ((F.map x y ≫ eqToHom (by rw [h, h])) ≫ 𝟙 _) ≫
    eqToHom (congrArg₂ (fun a b : β ↦ a ⟶[SSet.{u}] b) (h x).symm (h y).symm) = F.map x y
  rw [Category.comp_id, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem enrichedMap_transport_of_eq {α : Type u} {β : Type v}
    [EnrichedCategory SSet.{u} α] [EnrichedCategory SSet.{u} β]
    {F G : EnrichedFunctor SSet.{u} α β} (h : F = G) (x y : α) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst G
  rw [eqToHom_refl, Category.comp_id]

private theorem fullEnrichmentInclusion_cancel {α γ : Type u} {β : Type v}
    [EnrichedCategory SSet.{u} γ] [EnrichedCategory SSet.{u} β]
    (val : α → β) (hinj : Function.Injective val)
    {F G : EnrichedFunctor SSet.{u} γ (FullEnrichment val)}
    (h : F.comp SSet.{u} (fullEnrichmentInclusion val) = G.comp SSet.{u} (fullEnrichmentInclusion val)) :
    F = G := by
  have hObj (x : γ) : F.obj x = G.obj x :=
    FullEnrichment.ext (hinj (congrArg (fun K ↦ K.obj x) h))
  refine EnrichedFunctor.ext _ hObj (fun x y ↦ ?_)
  have hh := enrichedMap_transport_of_eq h x y
  have ht : (F.obj x ⟶[SSet.{u}] F.obj y) = (G.obj x ⟶[SSet.{u}] G.obj y) := by rw [hObj, hObj]
  change (F.map x y ≫ 𝟙 _) ≫ eqToHom ht = G.map x y ≫ 𝟙 _ at hh
  simpa only [Category.comp_id] using hh

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
