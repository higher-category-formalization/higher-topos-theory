module

public import HigherToposTheory.Chapter3.OrdinaryFreshIdentityChains
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityNerve
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityChains

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.FreshIdentity

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]

private def mapObject (F : C ⥤ D) (x : FreshIdentity C) : FreshIdentity D :=
  ⟨F.obj x.original⟩

private def mapArrow (F : C ⥤ D) {x y : FreshIdentity C} :
    Hom x y → Hom (mapObject F x) (mapObject F y) :=
  fun f ↦ match f with
    | Sum.inl e => Sum.inl ⟨congrArg (mapObject F) e.down⟩
    | Sum.inr f => Sum.inr (F.map f)

/-- An ordinary functor preserves freshness and maps old arrows by its
original action, including old identity arrows. -/
def mapFunctor (F : C ⥤ D) : FreshIdentity C ⥤ FreshIdentity D where
  obj := mapObject F
  map := mapArrow F
  map_id _ := rfl
  map_comp {x y z} f g := by
    change Hom x y at f
    change Hom y z at g
    cases f with
    | inl e =>
      rcases e with ⟨h⟩
      cases h
      rfl
    | inr f =>
      cases g with
      | inl e =>
        rcases e with ⟨h⟩
        cases h
        rfl
      | inr g => exact congrArg Sum.inr (F.map_comp f g)

theorem mapFunctor_id : mapFunctor (𝟭 C) = 𝟭 (FreshIdentity C) := by
  refine CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl) (fun x y f ↦ ?_)
  change Hom x y at f
  cases x
  cases y
  cases f <;> simp only [eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl

theorem mapFunctor_comp (F : C ⥤ D) (G : D ⥤ E) :
    mapFunctor (F ⋙ G) = mapFunctor F ⋙ mapFunctor G := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y f ↦ ?_)
  change Hom x y at f
  cases f <;> simp only [eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl

theorem mapFunctor_collapse (F : C ⥤ D) :
    mapFunctor F ⋙ collapse D = collapse C ⋙ F := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Hom x y at f
  cases f with
  | inl e =>
    rcases e with ⟨h⟩
    cases h
    exact (F.map_id _).symm
  | inr f => rfl

/-- The category of fresh identities is functorial on original strict
ordinary maps. -/
def catFunctor : Cat.{u, u} ⥤ Cat.{u, u} where
  obj C := Cat.of (FreshIdentity C)
  map f := (mapFunctor f.toFunctor).toCatHom
  map_id _ := Cat.ext mapFunctor_id
  map_comp f g := Cat.ext (mapFunctor_comp f.toFunctor g.toFunctor)

/-- The original geometric collapse commutes with every ordinary map. -/
def catCollapse : catFunctor.{u} ⟶ 𝟭 Cat.{u, u} where
  app C := (collapse C).toCatHom
  naturality _ _ f := Cat.ext (mapFunctor_collapse f.toFunctor)

/-- The original chain charts commute with every strict ordinary map. -/
theorem oldChain_comp {n : ℕ} (a : ComposableArrows C n) (F : C ⥤ D) :
    oldChain (a ⋙ F) = oldChain a ⋙ mapFunctor F := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change chainMap (a ⋙ F) f = (mapFunctor F).map (chainMap a f)
  by_cases h : i = j
  · subst j
    simp [chainMap]
    rfl
  · rw [chainMap, chainMap, dite_eq_right h, dite_eq_right h]
    rfl

end

end HigherToposTheory.FreshIdentity
