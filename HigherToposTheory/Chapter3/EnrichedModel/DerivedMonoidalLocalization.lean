module

public import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.TensorWordBoundary

/-!
# Derived monoidal localization with a cofibrant unit

The monoidal structure on the homotopy category is obtained by localizing the full
subcategory of cofibrant objects. The original localization functor is lax monoidal.
This supplies the derived comparison for the opening of
[HTT §A.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=875).
The printed strong monoidal comparison requires additional hypotheses, as
recorded in [Hub #3356](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3356).
The lax comparison allows change of enrichment using the original Hom objects
and the images of their original maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
open HomotopicalAlgebra.CofibrantObject.HoCat (pResolutionObj resolutionObj)

namespace HigherToposTheory.EnrichedModel

variable (V : Type*) [Category* V] [MonoidalCategory V] [ModelCategory V]

/-- The pushout-product axiom in the form used by the Book's enriched model construction. -/
class MonoidalModelPushoutProduct : Prop where
  cofibration (P Q : Arrow V) : Cofibration P.hom → Cofibration Q.hom →
    Cofibration (P □ Q).hom
  weakEquivalence_left (P Q : Arrow V) : Cofibration P.hom → Cofibration Q.hom →
    WeakEquivalence P.hom → WeakEquivalence (P □ Q).hom
  weakEquivalence_right (P Q : Arrow V) : Cofibration P.hom → Cofibration Q.hom →
    WeakEquivalence Q.hom → WeakEquivalence (P □ Q).hom

namespace MonoidalModelPushoutProduct

variable {V} [MonoidalModelPushoutProduct V]
variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

instance tensor_isCofibrant (X Y : V) [IsCofibrant X] [IsCofibrant Y] :
    IsCofibrant (X ⊗ Y) := by
  apply (isCofibrant_iff_of_isInitial ((initial.to X) ▷ Y)
    (initialIsInitial.isInitialObj (tensorRight Y) _)).2
  apply (cofibration_iff _).2
  exact whiskerRight_mem_of_pushoutProduct (cofibrations V) Y (initial.to X)
    ((cofibration_iff _).1 (cofibration (Arrow.mk (initial.to X))
      (Arrow.mk (initial.to Y)) (inferInstanceAs (Cofibration (initial.to X)))
      (inferInstanceAs (Cofibration (initial.to Y)))))

instance cofibrantObjects_isMonoidal [IsCofibrant (𝟙_ V)] :
    (cofibrantObjects V).IsMonoidal where
  prop_unit := inferInstanceAs (IsCofibrant (𝟙_ V))
  prop_tensor X Y hX hY := by
    have : IsCofibrant X := hX
    have : IsCofibrant Y := hY
    exact inferInstanceAs (IsCofibrant (X ⊗ Y))

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)] in
theorem weakEquivalence_whiskerLeft (A : V) [IsCofibrant A] {X Y : V}
    [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence (A ◁ f) := by
  apply weakEquivalence_map_between_cofibrants (tensorLeft A) _ f
  intro X' Y' g hg hw
  exact (weakEquivalence_iff _).2
    (whiskerLeft_mem_of_pushoutProduct (weakEquivalences V) A g
      ((weakEquivalence_iff _).1 (weakEquivalence_right (Arrow.mk (initial.to A))
        (Arrow.mk g) (inferInstanceAs (Cofibration (initial.to A))) hg hw)))

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
theorem weakEquivalence_whiskerRight (A : V) [IsCofibrant A] {X Y : V}
    [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence (f ▷ A) := by
  apply weakEquivalence_map_between_cofibrants (tensorRight A) _ f
  intro X' Y' g hg hw
  exact (weakEquivalence_iff _).2
    (whiskerRight_mem_of_pushoutProduct (weakEquivalences V) A g
      ((weakEquivalence_iff _).1 (weakEquivalence_left (Arrow.mk g)
        (Arrow.mk (initial.to A)) hg (inferInstanceAs (Cofibration (initial.to A))) hw)))

instance cofibrantWeakEquivalences_isMonoidal [IsCofibrant (𝟙_ V)] :
    (weakEquivalences (CofibrantObject V)).IsMonoidal where
  whiskerLeft A X Y f hf := by
    have : WeakEquivalence f.hom := (weakEquivalence_iff _).2 (show
      weakEquivalences V f.hom from hf)
    change weakEquivalences V (A.obj ◁ f.hom)
    exact (weakEquivalence_iff _).1 (weakEquivalence_whiskerLeft A.obj f.hom)
  whiskerRight {X Y} f hf A := by
    have : WeakEquivalence f.hom := (weakEquivalence_iff _).2 (show
      weakEquivalences V f.hom from hf)
    change weakEquivalences V (f.hom ▷ A.obj)
    exact (weakEquivalence_iff _).1 (weakEquivalence_whiskerRight A.obj f.hom)

end MonoidalModelPushoutProduct

noncomputable section

namespace DerivedMonoidalLocalization

variable {V} [MonoidalModelPushoutProduct V] [IsCofibrant (𝟙_ V)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {D : Type*} [Category* D] (L : V ⥤ D) [L.IsLocalization (weakEquivalences V)]

local notation "Wc" => weakEquivalences (CofibrantObject V)
local notation "Lc" => CofibrantObject.ι ⋙ L

/-- The target of the specified localization, equipped with the derived monoidal structure. -/
noncomputable abbrev Target := LocalizedMonoidal Lc Wc (Iso.refl _)

/-- The strong monoidal localization on the full subcategory of cofibrant objects. -/
noncomputable abbrev onCofibrants : CofibrantObject V ⥤ Target L :=
  Localization.Monoidal.toMonoidalCategory Lc Wc (Iso.refl _)

/-- The original localization functor with the derived monoidal structure on its target. -/
abbrev functor : V ⥤ Target L := L

instance : (functor L).IsLocalization (weakEquivalences V) :=
  inferInstanceAs (L.IsLocalization (weakEquivalences V))

@[simp]
theorem functor_obj (X : V) : (functor L).obj X = L.obj X := rfl

@[simp]
theorem functor_map {X Y : V} (f : X ⟶ Y) : (functor L).map f = L.map f := rfl

variable {L}

/-- A trivial-fibration replacement becomes an isomorphism under the original localization. -/
instance replacement_isIso (X : V) : IsIso ((functor L).map (pResolutionObj X)) :=
  Localization.inverts (functor L) _ _ ((weakEquivalence_iff _).1 inferInstance)

variable (L)

/-- The comparison of the derived tensor with the original tensor. -/
noncomputable def tensorator (X Y : V) :
    (functor L).obj X ⊗ (functor L).obj Y ⟶ (functor L).obj (X ⊗ Y) :=
  inv ((functor L).map (pResolutionObj X) ⊗ₘ (functor L).map (pResolutionObj Y)) ≫
    Functor.LaxMonoidal.μ (onCofibrants L) (CofibrantObject.mk (resolutionObj X))
      (CofibrantObject.mk (resolutionObj Y)) ≫
    (functor L).map (pResolutionObj X ⊗ₘ pResolutionObj Y)

omit [MonoidalCategory V] [MonoidalModelPushoutProduct V] [IsCofibrant (𝟙_ V)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem exists_lift_to_replacement {A X : V} [IsCofibrant A] (f : A ⟶ X) :
    ∃ g : A ⟶ resolutionObj X, g ≫ pResolutionObj X = f := by
  have sq : CommSq (initial.to _) (initial.to _) (pResolutionObj X) f :=
    ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

local notation "F" => (functor L)
local notation "μc" => Functor.LaxMonoidal.μ (onCofibrants L)

set_option backward.isDefEq.respectTransparency false in
/-- The tensorator is determined by its action on maps from cofibrant factors.
The two maps to the original factors may be arbitrary. -/
@[reassoc]
theorem tensorator_precomp {A B X Y : V} [IsCofibrant A] [IsCofibrant B]
    (f : A ⟶ X) (g : B ⟶ Y) :
    ((F).map f ⊗ₘ (F).map g) ≫ tensorator L X Y =
      μc (CofibrantObject.mk A) (CofibrantObject.mk B) ≫ (F).map (f ⊗ₘ g) := by
  obtain ⟨a, ha⟩ := exists_lift_to_replacement f
  obtain ⟨b, hb⟩ := exists_lift_to_replacement g
  have hn := Functor.LaxMonoidal.μ_natural_assoc (onCofibrants L)
    (CofibrantObject.homMk a) (CofibrantObject.homMk b)
    ((F).map (pResolutionObj X ⊗ₘ pResolutionObj Y))
  change ((F).map a ⊗ₘ (F).map b) ≫ _ =
    μc (CofibrantObject.mk A) (CofibrantObject.mk B) ≫
      (F).map (a ⊗ₘ b) ≫ (F).map (pResolutionObj X ⊗ₘ pResolutionObj Y) at hn
  rw [← ha, ← hb, (F).map_comp, (F).map_comp, ← tensorHom_comp_tensorHom, tensorator,
    Category.assoc, IsIso.hom_inv_id_assoc, hn, ← (F).map_comp, tensorHom_comp_tensorHom]

set_option backward.isDefEq.respectTransparency false in
/-- On the original cofibrant factors the tensorator is the strong monoidal
comparison of the cofibrant localization. -/
theorem tensorator_onCofibrants (X Y : V) [IsCofibrant X] [IsCofibrant Y] :
    tensorator L X Y = μc (CofibrantObject.mk X) (CofibrantObject.mk Y) := by
  have h := tensorator_precomp L (𝟙 X) (𝟙 Y)
  rw [(F).map_id X, (F).map_id Y, id_tensorHom_id, id_tensorHom_id, (F).map_id (X ⊗ Y),
    Category.id_comp] at h
  exact h.trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
instance tensorator_isIso (X Y : V) [IsCofibrant X] [IsCofibrant Y] :
    IsIso (tensorator L X Y) := by
  rw [tensorator_onCofibrants]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem tensorator_natural {X Y X' Y' : V} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((F).map f ⊗ₘ (F).map g) ≫ tensorator L X' Y' =
      tensorator L X Y ≫ (F).map (f ⊗ₘ g) := by
  apply (cancel_epi ((F).map (pResolutionObj X) ⊗ₘ (F).map (pResolutionObj Y))).1
  rw [tensorHom_comp_tensorHom_assoc, ← (F).map_comp, ← (F).map_comp,
    tensorator_precomp, tensorator_precomp_assoc, ← (F).map_comp, tensorHom_comp_tensorHom]

set_option backward.isDefEq.respectTransparency false in
theorem tensorator_associativity (X Y Z : V) :
    (tensorator L X Y ⊗ₘ 𝟙 ((F).obj Z)) ≫ tensorator L (X ⊗ Y) Z ≫
        (F).map (α_ X Y Z).hom =
      (α_ ((F).obj X) ((F).obj Y) ((F).obj Z)).hom ≫
        (𝟙 ((F).obj X) ⊗ₘ tensorator L Y Z) ≫ tensorator L X (Y ⊗ Z) := by
  let A := resolutionObj X
  let B := resolutionObj Y
  let C := resolutionObj Z
  let a : A ⟶ X := pResolutionObj X
  let b : B ⟶ Y := pResolutionObj Y
  let c : C ⟶ Z := pResolutionObj Z
  have : IsIso ((F).map a) := replacement_isIso X
  have : IsIso ((F).map b) := replacement_isIso Y
  have : IsIso ((F).map c) := replacement_isIso Z
  have : IsCofibrant A := inferInstanceAs (IsCofibrant (resolutionObj X))
  have : IsCofibrant B := inferInstanceAs (IsCofibrant (resolutionObj Y))
  have : IsCofibrant C := inferInstanceAs (IsCofibrant (resolutionObj Z))
  have h :
      (tensorator L A B ⊗ₘ 𝟙 ((F).obj C)) ≫ tensorator L (A ⊗ B) C ≫
          (F).map (α_ A B C).hom =
        (α_ ((F).obj A) ((F).obj B) ((F).obj C)).hom ≫
          (𝟙 ((F).obj A) ⊗ₘ tensorator L B C) ≫ tensorator L A (B ⊗ C) := by
    rw [tensorator_onCofibrants, tensorator_onCofibrants, tensorator_onCofibrants,
      tensorator_onCofibrants, tensorHom_id, id_tensorHom]
    exact Functor.LaxMonoidal.associativity (onCofibrants L)
      (CofibrantObject.mk A) (CofibrantObject.mk B) (CofibrantObject.mk C)
  apply (cancel_epi (((F).map a ⊗ₘ (F).map b) ⊗ₘ (F).map c)).1
  simp only [tensorHom_comp_tensorHom_assoc, associator_naturality_assoc, Category.comp_id,
    tensorator_natural]
  have hl := tensorHom_comp_tensorHom (tensorator L A B) (𝟙 _)
    ((F).map (a ⊗ₘ b)) ((F).map c)
  have hr := tensorHom_comp_tensorHom (𝟙 _) (tensorator L B C)
    ((F).map a) ((F).map (b ⊗ₘ c))
  simp only [Category.id_comp] at hl hr
  rw [← hl, ← hr]
  simp only [Category.assoc, tensorator_natural_assoc, tensorator_natural]
  rw [← (F).map_comp, associator_naturality, (F).map_comp]
  simpa only [Category.assoc] using
    congrArg (fun k ↦ k ≫ (F).map (a ⊗ₘ (b ⊗ₘ c))) h

set_option backward.isDefEq.respectTransparency false in
theorem tensorator_left_unitality (X : V) :
    (λ_ ((F).obj X)).hom = tensorator L (𝟙_ V) X ≫ (F).map (λ_ X).hom := by
  let A := resolutionObj X
  let a : A ⟶ X := pResolutionObj X
  have : IsCofibrant A := inferInstanceAs (IsCofibrant (resolutionObj X))
  have : IsIso ((F).map a) := replacement_isIso X
  have h : (λ_ ((F).obj A)).hom = tensorator L (𝟙_ V) A ≫ (F).map (λ_ A).hom := by
    have h' := Functor.LaxMonoidal.left_unitality (onCofibrants L) (CofibrantObject.mk A)
    change (λ_ ((F).obj A)).hom =
      𝟙 _ ▷ (F).obj A ≫ μc (CofibrantObject.mk (𝟙_ V)) (CofibrantObject.mk A) ≫
        (F).map (λ_ A).hom at h'
    simpa only [id_whiskerRight, Category.id_comp, tensorator_onCofibrants] using h'
  apply (cancel_epi ((𝟙_ (Target L)) ◁ (F).map a)).1
  have hn := tensorator_natural_assoc L (𝟙 (𝟙_ V)) a ((F).map (λ_ X).hom)
  rw [(F).map_id (𝟙_ V), id_tensorHom, id_tensorHom] at hn
  rw [leftUnitor_naturality]
  erw [hn]
  rw [← (F).map_comp, leftUnitor_naturality,
    (F).map_comp, h, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem tensorator_right_unitality (X : V) :
    (ρ_ ((F).obj X)).hom = tensorator L X (𝟙_ V) ≫ (F).map (ρ_ X).hom := by
  let A := resolutionObj X
  let a : A ⟶ X := pResolutionObj X
  have : IsCofibrant A := inferInstanceAs (IsCofibrant (resolutionObj X))
  have : IsIso ((F).map a) := replacement_isIso X
  have h : (ρ_ ((F).obj A)).hom = tensorator L A (𝟙_ V) ≫ (F).map (ρ_ A).hom := by
    have h' := Functor.LaxMonoidal.right_unitality (onCofibrants L) (CofibrantObject.mk A)
    change (ρ_ ((F).obj A)).hom =
      (F).obj A ◁ 𝟙 _ ≫ μc (CofibrantObject.mk A) (CofibrantObject.mk (𝟙_ V)) ≫
        (F).map (ρ_ A).hom at h'
    simpa only [whiskerLeft_id, Category.id_comp, tensorator_onCofibrants] using h'
  apply (cancel_epi ((F).map a ▷ (𝟙_ (Target L)))).1
  have hn := tensorator_natural_assoc L a (𝟙 (𝟙_ V)) ((F).map (ρ_ X).hom)
  rw [(F).map_id (𝟙_ V), tensorHom_id, tensorHom_id] at hn
  rw [rightUnitor_naturality]
  erw [hn]
  rw [← (F).map_comp, rightUnitor_naturality,
    (F).map_comp, h, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The original localization functor with its right-lax monoidal comparison. -/
instance : (functor L).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom (𝟙 _) (tensorator L)
    (tensorator_natural L) (tensorator_associativity L)
    (fun X ↦ by simpa only [id_tensorHom_id, Category.id_comp] using tensorator_left_unitality L X)
    (fun X ↦ by simpa only [id_tensorHom_id, Category.id_comp] using tensorator_right_unitality L X)

/-- The derived unit is the image of the original unit. -/
theorem ε_eq : Functor.LaxMonoidal.ε (functor L) = 𝟙 ((F).obj (𝟙_ V)) := rfl

/-- The lax structure has the comparison defined by the cofibrant replacements. -/
theorem μ_eq (X Y : V) : Functor.LaxMonoidal.μ (functor L) X Y = tensorator L X Y := rfl

instance : IsIso (Functor.LaxMonoidal.ε (functor L)) :=
  inferInstanceAs (IsIso (𝟙 ((functor L).obj (𝟙_ V))))

instance (X Y : V) [IsCofibrant X] [IsCofibrant Y] :
    IsIso (Functor.LaxMonoidal.μ (functor L) X Y) :=
  inferInstanceAs (IsIso (tensorator L X Y))

variable (V) in
/-- The lax monoidal localization at weak equivalences in Mathlib's canonical model. -/
abbrev homotopyBase := functor (weakEquivalences V).Q

end DerivedMonoidalLocalization

end

end HigherToposTheory.EnrichedModel
