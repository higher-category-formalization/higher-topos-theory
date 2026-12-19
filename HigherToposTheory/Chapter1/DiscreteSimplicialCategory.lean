module

public import HigherToposTheory.Chapter1.SimplicialCategoryDegreewise

/-!
# Discrete simplicial enrichment of an ordinary category

The hom simplicial sets are constant on the ordinary hom sets. In each
simplicial degree, the corresponding ordinary category has the original
objects, morphisms and composition.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The constant diagram of categories on the given ordinary category. -/
abbrev discreteSimplicialCategoryDegrees (C : Cat.{u, u}) : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj C

/-- The constant diagram of categories has the same objects in each degree. -/
abbrev discreteSimplicialCategoryFixedObjects (C : Cat.{u, u}) :
    FixedObjects (discreteSimplicialCategoryDegrees C) where
  Obj := C
  objEquiv _ := Equiv.refl C
  naturality _ _ := rfl

/-- The simplicial enrichment with constant homs given by the ordinary hom sets. -/
def discreteSimplicialCategory (C : Cat.{u, u}) : SmallSimplicialCategory.{u} :=
  simplicialCategoryOfFixedObjects (discreteSimplicialCategoryFixedObjects C)

/-- Simplex operators act by the identity on the ordinary hom set. -/
theorem discreteSimplicialHom_restrict {C : Cat.{u, u}} {x y : discreteSimplicialCategory C}
    {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e) (f : (show C from x) ⟶ (show C from y)) :
    (x ⟶[SSet.{u}] y).map a f = f := by
  change (𝟙 (show C from x)) ≫ f ≫ 𝟙 (show C from y) = f
  exact (@Category.id_comp C _ _ _ (f ≫ 𝟙 _)).trans (@Category.comp_id C _ _ _ f)

/-- An ordinary functor regarded as an enriched functor between categories with
constant simplicial homs. -/
def discreteSimplicialMap {C D : Cat.{u, u}} (F : C ⟶ D) :
    discreteSimplicialCategory C ⟶ discreteSimplicialCategory D where
  obj := F.toFunctor.obj
  map x y :=
    { app := fun _ ↦ ↾fun f ↦ F.toFunctor.map (show (show C from x) ⟶ (show C from y) from f)
      naturality := by
        intro d e a
        apply ConcreteCategory.hom_ext
        intro f
        exact (congrArg F.toFunctor.map (discreteSimplicialHom_restrict (C := C) (x := x) (y := y) a f)).trans
          (discreteSimplicialHom_restrict (C := D) (x := F.toFunctor.obj x) (y := F.toFunctor.obj y)
            a (F.toFunctor.map f)).symm }
  map_id x := by
    ext d : 2
    ext s
    exact F.toFunctor.map_id x
  map_comp x y z := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    exact F.toFunctor.map_comp f g

theorem discreteSimplicialMap_obj {C D : Cat.{u, u}} (F : C ⟶ D)
    (x : discreteSimplicialCategory C) : (discreteSimplicialMap F).obj x = F.toFunctor.obj x := rfl

/-- On every hom degree, a discretely enriched functor acts by the original
ordinary functor. -/
theorem discreteSimplicialMap_app {C D : Cat.{u, u}} (F : C ⟶ D) {x y : C}
    (d : SimplexCategoryᵒᵖ) (f : x ⟶ y) :
    ((discreteSimplicialMap F).map x y).app d f = F.toFunctor.map f := by
  rfl


end

end HigherToposTheory
