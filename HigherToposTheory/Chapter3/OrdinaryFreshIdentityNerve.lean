module

public import HigherToposTheory.Chapter4.NerveHomotopyTheorems

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory

/-- The objects of a category with a fresh strict identity at every
object. Original morphisms, including the old identities, remain. -/
structure FreshIdentity (C : Type u) where
  original : C

namespace FreshIdentity

variable {C : Type u} [SmallCategory C]

/-- A morphism is a fresh identity or an original arrow. -/
@[expose] def Hom (x y : FreshIdentity C) := Sum (PLift (x = y)) (x.original ⟶ y.original)

/-- Compose original arrows as before, with the fresh identities as units. -/
@[expose] def compose {x y z : FreshIdentity C} : Hom x y → Hom y z → Hom x z
  | Sum.inl ⟨rfl⟩, g => g
  | Sum.inr f, Sum.inl ⟨rfl⟩ => Sum.inr f
  | Sum.inr f, Sum.inr g => Sum.inr (f ≫ g)

instance : Category.{u} (FreshIdentity C) where
  Hom := Hom
  id _ := Sum.inl ⟨rfl⟩
  comp f g := by exact compose f g
  id_comp _ := rfl
  comp_id f := by
    cases f with
    | inl p => cases p.down; rfl
    | inr _ => rfl
  assoc f g h := by
    cases f with
    | inl p => cases p.down; rfl
    | inr f =>
      cases g with
      | inl p => cases p.down; rfl
      | inr g =>
        cases h with
        | inl p => cases p.down; rfl
        | inr h => exact congrArg Sum.inr (Category.assoc f g h)

variable (C)

/-- On morphisms, collapse a fresh identity to the original identity
and retain the original arrow in the other summand. -/
@[expose] def collapseHom {x y : FreshIdentity C} : Hom x y → (x.original ⟶ y.original)
  | Sum.inl ⟨rfl⟩ => 𝟙 _
  | Sum.inr f => f

/-- Collapse the added identities to the original identities. -/
@[expose] def collapse : FreshIdentity C ⥤ C where
  obj x := x.original
  map f := by exact collapseHom C f
  map_id _ := rfl
  map_comp {x y z} f g := by
    change Hom x y at f
    change Hom y z at g
    cases f with
    | inl p => cases p.down; exact (Category.id_comp _).symm
    | inr f =>
      cases g with
      | inl p => cases p.down; exact (Category.comp_id _).symm
      | inr g => rfl

/-- An original arrow is included as an old morphism, including in the
case where it was an identity of the original category. -/
@[expose] def old {x y : FreshIdentity C} (f : (collapse C).obj x ⟶ (collapse C).obj y) : x ⟶ y :=
  by exact Sum.inr f

theorem collapse_map_old {x y : FreshIdentity C} (f : (collapse C).obj x ⟶ (collapse C).obj y) :
    (collapse C).map (old C f) = f :=
  rfl

theorem comp_old {x y z : FreshIdentity C} (f : x ⟶ y)
    (g : (collapse C).obj y ⟶ (collapse C).obj z) :
    f ≫ old C g = old C ((collapse C).map f ≫ g) := by
  change Hom x y at f
  cases f with
  | inl p =>
    cases p.down
    exact congrArg Sum.inr (Category.id_comp g).symm
  | inr f => rfl

variable {C}

private def center (c : C) : CostructuredArrow (collapse C) c :=
  by exact CostructuredArrow.mk (Y := (⟨c⟩ : FreshIdentity C)) (𝟙 c)

private def contractOver (c : C) :
    𝟭 (CostructuredArrow (collapse C) c) ⟶ (Functor.const _).obj (center c) where
  app a := by
    refine CostructuredArrow.homMk (old C (x := a.left) (y := ⟨c⟩) a.hom) ?_
    change a.hom ≫ 𝟙 c = a.hom
    exact Category.comp_id a.hom
  naturality a b f := by
    apply CostructuredArrow.hom_ext
    change f.left ≫ old C (y := ⟨c⟩) b.hom = old C (y := ⟨c⟩) a.hom ≫ 𝟙 _
    rw [Category.comp_id]
    exact (comp_old C f.left (z := ⟨c⟩) b.hom).trans
      (congrArg (old C (x := a.left) (y := ⟨c⟩)) (CostructuredArrow.w f))

/-- Collapsing the added strict identities is a geometric weak
equivalence. Each actual comma nerve contracts to the original identity
using old arrows, even when the arrow at the center is an old identity. -/
theorem geometricWeakEquivalences_collapse :
    simplicialGeometricWeakEquivalences (nerveMap (collapse C)) := by
  apply simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_costructuredArrow
  intro c
  exact isWeaklyContractible_nerve_of_zigzag_const (center c) (Zigzag.of_hom (contractOver c))

end FreshIdentity

end HigherToposTheory
