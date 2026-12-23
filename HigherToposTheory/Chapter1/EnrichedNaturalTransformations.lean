module

public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Enriched natural transformations

HTT Remark A.1.4.4. The naturality square is an equality of morphisms in the
enriching category. Its components are morphisms in the underlying category.

Mathlib writes enriched composition in path order. For enrichment over the
monoidal opposite of the source category, unwrapping the tensor gives HTT's
composition order without a braiding.
-/

public section

open CategoryTheory Category MonoidalCategory

universe u v h k

namespace HigherToposTheory

section PathOrder

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type h} {D : Type k} [EnrichedCategory V C] [EnrichedCategory V D]

/-- The enriched functors with genuine enriched natural transformations as morphisms. -/
@[expose] def EnrichedFunctorCategory (V : Type u) [Category.{v} V] [MonoidalCategory V]
    (C : Type h) (D : Type k) [EnrichedCategory V C] [EnrichedCategory V D] :=
  EnrichedFunctor V C D

namespace EnrichedFunctorCategory

/-- Regard an enriched functor as an object of the enriched functor category. -/
@[expose] def of (F : EnrichedFunctor V C D) : EnrichedFunctorCategory V C D := F

/-- The enriched functor represented by an object. -/
@[expose] def toEnrichedFunctor (F : EnrichedFunctorCategory V C D) : EnrichedFunctor V C D := F

variable {F G H : EnrichedFunctor V C D}

/-- A component is a morphism in the underlying category. -/
abbrev Component (F G : EnrichedFunctor V C D) (X : C) :=
  ForgetEnrichment.of V (F.obj X) ⟶ ForgetEnrichment.of V (G.obj X)

private theorem naturality_iff (a : ∀ X, Component F G X) (X Y : C) :
    ((𝟙_ (Center V)).2.β (X ⟶[V] Y)).hom ≫
        (F.map X Y ⊗ₘ ForgetEnrichment.homTo V (a Y)) ≫ eComp V _ _ _ =
      (ForgetEnrichment.homTo V (a X) ⊗ₘ G.map X Y) ≫ eComp V _ _ _ ↔
    F.map X Y ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj X)) (a Y) =
      G.map X Y ≫ eHomWhiskerRight V (a X) (ForgetEnrichment.of V (G.obj Y)) := by
  erw [← cancel_epi (λ_ (X ⟶[V] Y)).inv]
  simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  erw [assoc, Iso.inv_hom_id_assoc, rightUnitor_inv_comp_tensorHom_assoc,
    leftUnitor_inv_comp_tensorHom_assoc]
  rfl

/-- The unit-graded identity transformation. -/
def gradedId (F : EnrichedFunctor V C D) : GradedNatTrans (𝟙_ (Center V)) F F where
  app X := ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V (F.obj X)))
  naturality X Y := (naturality_iff (fun X ↦ 𝟙 (ForgetEnrichment.of V (F.obj X))) X Y).2 (by
    erw [eHomWhiskerLeft_id, eHomWhiskerRight_id]
    rfl)

/-- Vertical composition of unit-graded transformations. -/
def gradedComp (a : GradedNatTrans (𝟙_ (Center V)) F G)
    (b : GradedNatTrans (𝟙_ (Center V)) G H) : GradedNatTrans (𝟙_ (Center V)) F H where
  app X := ForgetEnrichment.homTo V (ForgetEnrichment.homOf V (a.app X) ≫
    ForgetEnrichment.homOf V (b.app X))
  naturality X Y := by
    let f : ∀ X, Component F G X := fun X ↦ ForgetEnrichment.homOf V (a.app X)
    let g : ∀ X, Component G H X := fun X ↦ ForgetEnrichment.homOf V (b.app X)
    apply (naturality_iff (fun X ↦ f X ≫ g X) X Y).2
    have hf := (naturality_iff f X Y).1 (a.naturality X Y)
    have hg := (naturality_iff g X Y).1 (b.naturality X Y)
    erw [eHomWhiskerLeft_comp, ← assoc, hf, assoc, ← eHom_whisker_exchange, ← assoc, hg,
      assoc, ← eHomWhiskerRight_comp]

instance : Category.{max h v} (EnrichedFunctorCategory V C D) where
  Hom F G := GradedNatTrans (𝟙_ (Center V)) F.toEnrichedFunctor G.toEnrichedFunctor
  id F := gradedId F.toEnrichedFunctor
  comp a b := gradedComp a b
  id_comp a := by
    ext X
    exact congrArg (ForgetEnrichment.homTo V)
      (Category.id_comp (ForgetEnrichment.homOf V (a.app X)))
  comp_id a := by
    ext X
    exact congrArg (ForgetEnrichment.homTo V)
      (Category.comp_id (ForgetEnrichment.homOf V (a.app X)))
  assoc a b c := by
    ext X
    exact congrArg (ForgetEnrichment.homTo V)
      (Category.assoc (ForgetEnrichment.homOf V (a.app X))
        (ForgetEnrichment.homOf V (b.app X)) (ForgetEnrichment.homOf V (c.app X)))

/-- The morphisms are exactly Mathlib's transformations graded by the tensor unit of the center. -/
def homEquiv (F G : EnrichedFunctorCategory V C D) :
    (F ⟶ G) ≃ GradedNatTrans (𝟙_ (Center V)) F.toEnrichedFunctor G.toEnrichedFunctor :=
  Equiv.refl _

open BraidedCategory in
/-- When a braided category supplies its unit half-braiding, the resulting transformation
type is the same. This includes the transformations of simplicial presheaves. -/
def homEquivBraidedUnit [BraidedCategory V] (F G : EnrichedFunctorCategory V C D) :
    (F ⟶ G) ≃ GradedNatTrans ((Center.ofBraided V).obj (𝟙_ V))
      F.toEnrichedFunctor G.toEnrichedFunctor := by
  have h (A : V) : (((Center.ofBraided V).obj (𝟙_ V)).2.β A).hom =
      ((𝟙_ (Center V)).2.β A).hom := by
    rw [Center.tensorUnit_β]
    exact braiding_tensorUnit_left A
  refine (homEquiv F G).trans {
    toFun := fun a ↦ ⟨a.app, fun X Y ↦ ?_⟩
    invFun := fun a ↦ ⟨a.app, fun X Y ↦ ?_⟩
    left_inv := fun _ ↦ GradedNatTrans.ext rfl
    right_inv := fun _ ↦ GradedNatTrans.ext rfl }
  · simpa only [h] using! a.naturality X Y
  · simpa only [h] using! a.naturality X Y

variable {P Q R : EnrichedFunctorCategory V C D}

/-- The component of an enriched natural transformation as an underlying morphism. -/
def app (a : P ⟶ Q) (X : C) : Component P.toEnrichedFunctor Q.toEnrichedFunctor X :=
  ForgetEnrichment.homOf V ((homEquiv P Q a).app X)

/-- Changing the unit half-braiding leaves the component of a transformation unchanged. -/
theorem homEquivBraidedUnit_app [BraidedCategory V] (a : P ⟶ Q) (X : C) :
    (homEquivBraidedUnit P Q a).app X = ForgetEnrichment.homTo V (app a X) := by
  exact (ForgetEnrichment.homTo_homOf V ((homEquiv P Q a).app X)).symm

/-- The naturality square of HTT Remark A.1.4.4 is a square of enriching morphisms. -/
theorem naturality (a : P ⟶ Q) (X Y : C) :
    P.toEnrichedFunctor.map X Y ≫
      eHomWhiskerLeft V (ForgetEnrichment.of V (P.toEnrichedFunctor.obj X)) (app a Y) =
    Q.toEnrichedFunctor.map X Y ≫
      eHomWhiskerRight V (app a X) (ForgetEnrichment.of V (Q.toEnrichedFunctor.obj Y)) :=
  (naturality_iff (app a) X Y).1 ((homEquiv P Q a).naturality X Y)

/-- A family satisfying the actual enriched naturality squares defines an enriched transformation. -/
def homOfComponents (a : ∀ X, Component P.toEnrichedFunctor Q.toEnrichedFunctor X)
    (ha : ∀ X Y : C,
      P.toEnrichedFunctor.map X Y ≫
        eHomWhiskerLeft V (ForgetEnrichment.of V (P.toEnrichedFunctor.obj X)) (a Y) =
      Q.toEnrichedFunctor.map X Y ≫
        eHomWhiskerRight V (a X) (ForgetEnrichment.of V (Q.toEnrichedFunctor.obj Y))) : P ⟶ Q :=
  (homEquiv P Q).symm ⟨fun X ↦ ForgetEnrichment.homTo V (a X),
    fun X Y ↦ (naturality_iff a X Y).2 (ha X Y)⟩

@[simp] theorem app_homOfComponents
    (a : ∀ X, Component P.toEnrichedFunctor Q.toEnrichedFunctor X) (ha) (X : C) :
    app (homOfComponents a ha) X = a X := by rfl

@[ext] theorem hom_ext {a b : P ⟶ Q} (h : ∀ X, app a X = app b X) : a = b := by
  apply (homEquiv P Q).injective
  exact GradedNatTrans.ext (funext fun X ↦ congrArg (ForgetEnrichment.homTo V) (h X))

@[simp] theorem app_id (P : EnrichedFunctorCategory V C D) (X : C) :
    app (𝟙 P) X = 𝟙 _ := by rfl

@[simp] theorem app_comp (a : P ⟶ Q) (b : Q ⟶ R) (X : C) :
    app (a ≫ b) X = app a X ≫ app b X := by rfl

end EnrichedFunctorCategory

end PathOrder

namespace EnrichedFunctorCategory

open MonoidalOpposite

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type h} {D : Type k}

/-- The unit-preservation equation viewed in the source enriching category. -/
theorem source_map_id [EnrichedCategory Vᴹᵒᵖ C] [EnrichedCategory Vᴹᵒᵖ D]
    (F : EnrichedFunctor Vᴹᵒᵖ C D) (X : C) :
    (eId Vᴹᵒᵖ X).unmop ≫ (F.map X X).unmop = (eId Vᴹᵒᵖ (F.obj X)).unmop := by
  simpa only [unmop_comp] using congrArg Quiver.Hom.unmop (F.map_id X)

/-- The composition-preservation equation in HTT's tensor order. -/
theorem source_map_comp [EnrichedCategory Vᴹᵒᵖ C] [EnrichedCategory Vᴹᵒᵖ D]
    (F : EnrichedFunctor Vᴹᵒᵖ C D) (X Y Z : C) :
    (eComp Vᴹᵒᵖ X Y Z).unmop ≫ (F.map X Z).unmop =
      ((F.map Y Z).unmop ⊗ₘ (F.map X Y).unmop) ≫
        (eComp Vᴹᵒᵖ (F.obj X) (F.obj Y) (F.obj Z)).unmop := by
  simpa only [unmop_comp, unmop_tensorHom] using congrArg Quiver.Hom.unmop (F.map_comp X Y Z)

end EnrichedFunctorCategory

end HigherToposTheory
