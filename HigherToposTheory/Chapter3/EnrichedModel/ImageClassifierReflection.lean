module

public import HigherToposTheory.Chapter3.EnrichedModel.ImageModelLocalization
public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLiftWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedIsoTests
public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion

/-! # Reflection of a chosen localized inverse on an enriched image -/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open CategoryTheory.Functor.LaxMonoidal

namespace HigherToposTheory.EnrichedModel

universe w v u u'

noncomputable section

attribute [local instance] enrichedCategory

variable {S : Type u} {T : Type u'} [Category.{w} S] [Category.{max w v} T]
  [MonoidalCategory S] [MonoidalCategory T] [ModelCategory S] [ModelCategory T]
  [(weakEquivalences S).IsMonoidal] [(weakEquivalences T).IsMonoidal]
  (J : S ⥤ T) [J.Monoidal]
  (hW : weakEquivalences S ≤ (weakEquivalences T).inverseImage J)

/-- Change of base on the homotopy category of an actual enriched image. -/
def imageHomotopyComparison (C : Enr (V := S)) : HoEnr C ⥤ HoEnr ((changeBaseLift.{w, v} J).obj C) :=
  localizedUnderlyingChangeBase J
      (fun f hf ↦ (weakEquivalence_iff _).2 (hW f ((weakEquivalence_iff _).1 hf))) C ⋙
    { obj := fun x ↦ toHo ((changeBaseLift.{w, v} J).obj C) (ULift.up (show C from x))
      map := fun g ↦ g
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }

omit [MonoidalCategory S] [MonoidalCategory T] [(weakEquivalences S).IsMonoidal]
  [(weakEquivalences T).IsMonoidal] [J.Monoidal] in
include hW in
private theorem imagePreservesWeakEquivalence {X Y : S} (f : X ⟶ Y) (hf : WeakEquivalence f) :
    WeakEquivalence (J.map f) := (weakEquivalence_iff _).2 (hW f ((weakEquivalence_iff _).1 hf))

local notation "hWeak" => imagePreservesWeakEquivalence J hW
local notation "L" => localizedBaseChangeOfWeakEquivalences J hWeak
local notation "E" => localizedBaseChangeOfWeakEquivalencesIso J hWeak

set_option backward.isDefEq.respectTransparency false in
private theorem imageHomotopyComparison_map_eq (C : Enr (V := S)) {x y : C}
    (f : toHo C x ⟶ toHo C y) :
    (imageHomotopyComparison J hW C).map f =
      ForgetEnrichment.homOf (localizedModelBase T) (ε L ≫ (L).map f ≫ (E).hom.app (x ⟶[S] y)) := by
  change ((ε L ≫ (L).map f) ≫ (E).hom.app (x ⟶[S] y)) ≫ 𝟙 _ =
    ε L ≫ (L).map f ≫ (E).hom.app (x ⟶[S] y)
  simp only [Category.comp_id, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Bijectivity of the model-localization Hom comparison gives bijectivity of
the actual homotopy-category functor on each pair of original objects. -/
theorem imageHomotopyComparison_map_bijective
    (hHom : ∀ X Y : S,
      Function.Bijective (fun g : localizedHom X Y ↦ (modelLocalizationComparison J hW).map g))
    (C : Enr (V := S)) (x y : C) :
    Function.Bijective (fun f : toHo C x ⟶ toHo C y ↦ (imageHomotopyComparison J hW C).map f) := by
  let a := (Functor.Monoidal.εIso (homotopyBase S)).homCongr (Iso.refl ((homotopyBase S).obj (x ⟶[S] y)))
  let e := Functor.Monoidal.εIso L ≪≫ (L).mapIso (Functor.Monoidal.εIso (homotopyBase S))
  let b := e.symm.homCongr ((E).app (x ⟶[S] y))
  have hBase : Function.Bijective (fun g : localizedHom (𝟙_ S) (x ⟶[S] y) ↦ (L).map g) :=
    hHom (𝟙_ S) (x ⟶[S] y)
  have h := b.bijective.comp (hBase.comp a.bijective)
  have hm (f : toHo C x ⟶ toHo C y) : (imageHomotopyComparison J hW C).map f = b ((L).map (a f)) := by
    rw [imageHomotopyComparison_map_eq]
    change ε L ≫ (L).map f ≫ (E).hom.app (x ⟶[S] y) =
      (ε L ≫ (L).map (ε (homotopyBase S))) ≫
        (L).map ((Functor.Monoidal.εIso (homotopyBase S)).inv ≫ f ≫ 𝟙 _) ≫ (E).hom.app (x ⟶[S] y)
    simp only [Category.comp_id, Category.assoc]
    have he : ε (homotopyBase S) ≫ (Functor.Monoidal.εIso (homotopyBase S)).inv = 𝟙 _ :=
      (Functor.Monoidal.εIso (homotopyBase S)).hom_inv_id
    rw [← (L).map_comp_assoc, ← Category.assoc (ε (homotopyBase S)), he, Category.id_comp]
  refine ⟨fun f g eq ↦ h.1 ((hm f).symm.trans (eq.trans (hm g))), ?_⟩
  intro g
  obtain ⟨f, hf⟩ := h.2 g
  exact ⟨f, (hm f).trans hf⟩

variable [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X)]
  [PreservesColimit (Functor.empty.{0} S) J]

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
/-- The homotopy-category comparison sends the original localized arrow to
the literal classifier obtained using the walking-arrow unit isomorphism. -/
theorem imageHomotopyComparison_map_classifiedEdge {C : Enr (V := S)}
    (f : walkingArrow (𝟙_ S) ⟶ C) :
    (imageHomotopyComparison J hW C).map (localizedClassifiedEdge f) =
      localizedClassifiedEdge (liftLocalizationInterval.{w, v} J f) := by
  let x := f.obj WalkingArrow.Obj.source
  let y := f.obj WalkingArrow.Obj.target
  let m : 𝟙_ S ⟶ (x ⟶[S] y) := f.map WalkingArrow.Obj.source WalkingArrow.Obj.target
  have hMap := imageHomotopyComparison_map_eq J hW C (x := x) (y := y) (localizedClassifiedEdge f)
  have hn : (L).map ((homotopyBase S).map m) ≫ (E).hom.app (x ⟶[S] y) =
      (E).hom.app (𝟙_ S) ≫ (homotopyBase T).map (J.map m) := (E).hom.naturality m
  have hUnit : (ε L ≫ (L).map (ε (homotopyBase S))) ≫ (E).hom.app (𝟙_ S) =
      ε (homotopyBase T) ≫ (homotopyBase T).map (ε J) :=
    NatTrans.IsMonoidal.unit (τ := (E).hom)
  have hEdge : ε L ≫ (L).map (ε (homotopyBase S) ≫ (homotopyBase S).map m) ≫
      (E).hom.app (x ⟶[S] y) = ε (homotopyBase T) ≫ (homotopyBase T).map (ε J ≫ J.map m) := by
    rw [(L).map_comp, Category.assoc, hn]
    simpa only [Category.assoc, (homotopyBase T).map_comp] using
      congrArg (fun k ↦ k ≫ (homotopyBase T).map (J.map m)) hUnit
  exact hMap.trans hEdge

set_option backward.isDefEq.respectTransparency false in
/-- A supplied localized inverse of the literal image classifier comes from
an inverse of the original classifier. The comparison sends that inverse to
the supplied one. -/
theorem exists_source_iso_of_imageClassifierIso
    (hHom : ∀ X Y : S,
      Function.Bijective (fun g : localizedHom X Y ↦ (modelLocalizationComparison J hW).map g))
    {C : Enr (V := S)} (f : walkingArrow (𝟙_ S) ⟶ C)
    (e : (imageHomotopyComparison J hW C).obj (toHo C (f.obj WalkingArrow.Obj.source)) ≅
      (imageHomotopyComparison J hW C).obj (toHo C (f.obj WalkingArrow.Obj.target)))
    (he : e.hom = localizedClassifiedEdge (liftLocalizationInterval.{w, v} J f)) :
    ∃ i : toHo C (f.obj WalkingArrow.Obj.source) ≅ toHo C (f.obj WalkingArrow.Obj.target),
      i.hom = localizedClassifiedEdge f ∧ (imageHomotopyComparison J hW C).map i.inv = e.inv := by
  let x := f.obj WalkingArrow.Obj.source
  let y := f.obj WalkingArrow.Obj.target
  let K := imageHomotopyComparison J hW C
  have hxy : K.map (localizedClassifiedEdge f) = e.hom :=
    (imageHomotopyComparison_map_classifiedEdge J hW f).trans he.symm
  obtain ⟨g, hg⟩ := (imageHomotopyComparison_map_bijective J hW hHom C y x).2 e.inv
  change K.map g = e.inv at hg
  have h₁ : localizedClassifiedEdge f ≫ g = 𝟙 (toHo C x) :=
    (imageHomotopyComparison_map_bijective J hW hHom C x x).1 (by
      change K.map (localizedClassifiedEdge f ≫ g) = K.map (𝟙 (toHo C x))
      rw [K.map_comp, K.map_id, hxy, hg, e.hom_inv_id])
  have h₂ : g ≫ localizedClassifiedEdge f = 𝟙 (toHo C y) :=
    (imageHomotopyComparison_map_bijective J hW hHom C y y).1 (by
      change K.map (g ≫ localizedClassifiedEdge f) = K.map (𝟙 (toHo C y))
      rw [K.map_comp, K.map_id, hxy, hg, e.inv_hom_id])
  exact ⟨⟨localizedClassifiedEdge f, g, h₁, h₂⟩, rfl, hg⟩

end

end HigherToposTheory.EnrichedModel
