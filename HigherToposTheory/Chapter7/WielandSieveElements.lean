module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Sigma.Basic

/-!
# Categories of elements of split sieves

For the orbit decomposition in the finite-site presentation of HTT Warning 7.2.2.31,
take `B` to be the opposite of the orbit site. The argument works over any small
category. A pointwise disjoint sum with tag-preserving restrictions induces an
isomorphism of categories over `B`, hence an isomorphism on small nerves.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherToposTheory.WielandProfiniteSite

variable {B : Type u} [SmallCategory B] {A : Type u} (Q : A → (B ⥤ Type u))

/-- Pointwise disjoint sum with the tag unchanged by every restriction. -/
def sigmaPresheaf : B ⥤ Type u where
  obj b := Σ a, (Q a).obj b
  map f := TypeCat.ofHom fun x ↦ ⟨x.1, (Q x.1).map f x.2⟩
  map_id b := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, x⟩
    exact congrArg (Sigma.mk a) (ConcreteCategory.congr_hom ((Q a).map_id b) x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, x⟩
    exact congrArg (Sigma.mk a) (ConcreteCategory.congr_hom ((Q a).map_comp f g) x)

/-- The projection from the categorical disjoint union to the common base. -/
abbrev sigmaElementsProj : (Σ a : A, (Q a).Elements) ⥤ B :=
  Sigma.desc fun a ↦ Functor.Elements.π (Q a)

namespace sigmaPresheaf

/-- The summand injection into the pointwise sum. -/
def tag (a : A) : Q a ⟶ sigmaPresheaf Q where
  app _ := TypeCat.ofHom fun x ↦ ⟨a, x⟩
  naturality _ _ _ := rfl

/-- Tag each element with the summand from which it comes. -/
def join : (Σ a : A, (Q a).Elements) ⥤ (sigmaPresheaf Q).Elements :=
  Sigma.desc fun a ↦ (tag Q a).mapElements

private theorem proj_join {X Y : Σ a : A, (Q a).Elements} :
    ∀ f : X ⟶ Y, ((join Q).map f).hom = (sigmaElementsProj Q).map f
  | Sigma.SigmaHom.mk _ => rfl

private theorem proj_injective {X Y : Σ a : A, (Q a).Elements} :
    ∀ {f g : X ⟶ Y}, (sigmaElementsProj Q).map f = (sigmaElementsProj Q).map g → f = g
  | Sigma.SigmaHom.mk _, Sigma.SigmaHom.mk _, h =>
    congrArg Sigma.SigmaHom.mk (Functor.Elements.hom_ext h)

/-- Read the summand of an element from its tag. -/
def splitObj (x : (sigmaPresheaf Q).Elements) : Σ a : A, (Q a).Elements :=
  ⟨x.val.1, (Q x.val.1).elementsMk x.obj x.val.2⟩

/-- An arrow lifts within a single summand. Eliminate the equality of the entire
tagged target before constructing the lift, retaining the original base arrow. -/
def splitMap {x y : (sigmaPresheaf Q).Elements} (f : x ⟶ y) :
    {g : splitObj Q x ⟶ splitObj Q y // (sigmaElementsProj Q).map g = f.hom} := by
  obtain @⟨b, s⟩ := y
  obtain ⟨g, h⟩ := f
  change x.obj ⟶ b at g
  change (sigmaPresheaf Q).map g x.val = s at h
  subst s
  exact ⟨Sigma.SigmaHom.mk (Functor.Elements.homMk g rfl), rfl⟩

/-- Return each element and arrow of the pointwise sum to its summand. -/
def split : (sigmaPresheaf Q).Elements ⥤ Σ a : A, (Q a).Elements where
  obj := splitObj Q
  map f := (splitMap Q f).val
  map_id x := by
    apply proj_injective Q
    rw [(splitMap Q (𝟙 x)).property, (sigmaElementsProj Q).map_id]
    rfl
  map_comp f g := by
    apply proj_injective Q
    rw [(splitMap Q (f ≫ g)).property, (sigmaElementsProj Q).map_comp,
      (splitMap Q f).property, (splitMap Q g).property]
    rfl

/-- Taking categories of elements commutes with disjoint sums. -/
def sumIso : Cat.of (Σ a : A, (Q a).Elements) ≅ Cat.of (sigmaPresheaf Q).Elements where
  hom := (join Q).toCatHom
  inv := (split Q).toCatHom
  hom_inv_id := by
    change (join Q ⋙ split Q).toCatHom = (𝟭 _).toCatHom
    apply congrArg Functor.toCatHom
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro X Y f
    change (splitMap Q ((join Q).map f)).val = 𝟙 X ≫ f ≫ 𝟙 Y
    rw [Category.id_comp, Category.comp_id]
    exact proj_injective Q ((splitMap Q _).property.trans (proj_join Q f))
  inv_hom_id := by
    change (split Q ⋙ join Q).toCatHom = (𝟭 _).toCatHom
    apply congrArg Functor.toCatHom
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro x y f
    change (join Q).map (splitMap Q f).val = 𝟙 x ≫ f ≫ 𝟙 y
    rw [Category.id_comp, Category.comp_id]
    exact Functor.Elements.hom_ext ((proj_join Q _).trans (splitMap Q f).property)

end sigmaPresheaf

open sigmaPresheaf

variable (P : B ⥤ Type u) (e : sigmaPresheaf Q ≅ P)

/-- Apply the splitting isomorphism on each tagged element. -/
def sigmaElementsIso : Cat.of (Σ a : A, (Q a).Elements) ≅ Cat.of P.Elements :=
  sumIso Q ≪≫ Functor.elementsFunctor.mapIso e

/-- The equivalence induced by the splitting, with the same base object on each summand. -/
def sigmaElementsEquiv : (Σ a : A, (Q a).Elements) ≌ P.Elements :=
  Cat.equivOfIso (sigmaElementsIso Q P e)

@[simp]
theorem sigmaElementsEquiv_functor_obj (a : A) (x : (Q a).Elements) :
    (sigmaElementsEquiv Q P e).functor.obj ⟨a, x⟩ =
      P.elementsMk x.obj (e.hom.app x.obj ⟨a, x.val⟩) := rfl

@[simp]
theorem sigmaElementsEquiv_functor_map_hom {a : A} {x y : (Q a).Elements} (f : x ⟶ y) :
    ((sigmaElementsEquiv Q P e).functor.map (Sigma.SigmaHom.mk f)).hom = f.hom := rfl

theorem sigmaElementsEquiv_functor_comp_π :
    (sigmaElementsEquiv Q P e).functor ⋙ Functor.Elements.π P = sigmaElementsProj Q := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro X Y f
  change ((join Q).map f).hom = 𝟙 _ ≫ (sigmaElementsProj Q).map f ≫ 𝟙 _
  rw [proj_join, Category.id_comp, Category.comp_id]

theorem sigmaElementsEquiv_inverse_comp_π :
    (sigmaElementsEquiv Q P e).inverse ⋙ sigmaElementsProj Q = Functor.Elements.π P := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro x y f
  change (sigmaElementsProj Q).map (splitMap Q (e.inv.mapElements.map f)).val =
    𝟙 _ ≫ f.hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact (splitMap Q (e.inv.mapElements.map f)).property

theorem nerveMap_sigmaElementsEquiv_functor_comp_π :
    nerveMap (sigmaElementsEquiv Q P e).functor ≫ nerveMap (Functor.Elements.π P) =
      nerveMap (sigmaElementsProj Q) := by
  change nerveMap ((sigmaElementsEquiv Q P e).functor ⋙ Functor.Elements.π P) = _
  rw [sigmaElementsEquiv_functor_comp_π]

theorem nerveMap_sigmaElementsEquiv_inverse_comp_π :
    nerveMap (sigmaElementsEquiv Q P e).inverse ≫ nerveMap (sigmaElementsProj Q) =
      nerveMap (Functor.Elements.π P) := by
  change nerveMap ((sigmaElementsEquiv Q P e).inverse ⋙ sigmaElementsProj Q) = _
  rw [sigmaElementsEquiv_inverse_comp_π]

theorem isIso_nerveMap_sigmaElementsEquiv :
    IsIso (nerveMap (sigmaElementsEquiv Q P e).functor) :=
  (nerveFunctor.mapIso (sigmaElementsIso Q P e)).isIso_hom

theorem isCategoricalEquivalence_nerveMap_sigmaElementsEquiv :
    SimplicialMap.IsCategoricalEquivalence (nerveMap (sigmaElementsEquiv Q P e).functor) := by
  have := isIso_nerveMap_sigmaElementsEquiv Q P e
  exact SimplicialMap.IsCategoricalEquivalence.of_isIso _

end HigherToposTheory.WielandProfiniteSite
