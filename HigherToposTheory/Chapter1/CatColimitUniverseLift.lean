module

public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Small colimits of categories under universe lift

`Cat.uliftFunctor : Cat.{u, u} ⥤ Cat.{max u v, max u v}` lifts the objects and the morphisms of a
small category to `ULift`. It commutes with the homotopy category functor up to a natural
isomorphism (`Cat.hoFunctorULiftIso`), because the homotopy category of a universe lift is the
universe lift of the homotopy category (`homotopyCategoryULiftEquivalence`, whose unit and counit
are identities). Small colimits in `Cat` are formed by applying the homotopy category functor to a
colimit of nerves, and the universe lift of simplicial sets preserves small colimits. Hence the
universe lift of small categories preserves small colimits (`Cat.uliftFunctor_preservesColimits`).

This is a tool for the large-target clause of
[HTT Remark 1.2.7.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=57): coherent
realization is computed degreewise by colimits of categories.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

/-- The universe lift of a category: the objects and the morphisms are lifted. -/
structure CatULift (C : Type u) : Type (max u v) where
  /-- The lifted object. -/
  up ::
  /-- The underlying object. -/
  down : C

/-- The universe lift of a category, with the lifted morphisms. -/
instance CatULift.category (C : Type u) [Category.{u} C] : Category.{max u v} (CatULift.{v} C) where
  Hom a b := ULift.{v} (a.down ⟶ b.down)
  id a := ULift.up (𝟙 a.down)
  comp f g := ULift.up (f.down ≫ g.down)

namespace CatULift

variable {C : Type u} [Category.{u} C]

@[ext]
theorem hom_ext {a b : CatULift.{v} C} {f g : a ⟶ b} (h : ULift.down f = ULift.down g) : f = g :=
  ULift.ext h

theorem id_down (a : CatULift.{v} C) : ULift.down (𝟙 a) = 𝟙 a.down := rfl

theorem comp_down {a b c : CatULift.{v} C} (f : a ⟶ b) (g : b ⟶ c) :
    ULift.down (f ≫ g) = ULift.down f ≫ ULift.down g := rfl

/-- The functor to the universe lift. -/
@[expose] def upFunctor : C ⥤ CatULift.{v} C where
  obj := up
  map f := ULift.up f

/-- The functor from the universe lift. -/
@[expose] def downFunctor : CatULift.{v} C ⥤ C where
  obj := down
  map f := ULift.down f

theorem upFunctor_comp_downFunctor : upFunctor.{v} ⋙ downFunctor.{v} = 𝟭 C := rfl

theorem downFunctor_comp_upFunctor : downFunctor.{v} ⋙ upFunctor.{v} = 𝟭 (CatULift.{v} C) := rfl

end CatULift

namespace Cat

/-- The universe lift of small categories. -/
@[expose] def uliftFunctor : Cat.{u, u} ⥤ Cat.{max u v, max u v} where
  obj C := Cat.of (CatULift.{v} C)
  map F := (CatULift.downFunctor ⋙ F.toFunctor ⋙ CatULift.upFunctor).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison from the homotopy category of a lifted simplicial set to the lift of the
homotopy category. -/
@[expose] def hoULiftHom (X : SSet.{u}) :
    hoFunctor.obj ((SSet.uliftFunctor.{v, u}).obj X) ⟶ uliftFunctor.{v}.obj (hoFunctor.obj X) :=
  (homotopyCategoryULiftDown.{v} X ⋙ CatULift.upFunctor.{v}).toCatHom

/-- The comparison from the lift of the homotopy category to the homotopy category of the lifted
simplicial set. -/
@[expose] def hoULiftInv (X : SSet.{u}) :
    uliftFunctor.{v}.obj (hoFunctor.obj X) ⟶ hoFunctor.obj ((SSet.uliftFunctor.{v, u}).obj X) :=
  (CatULift.downFunctor.{v} ⋙ homotopyCategoryULiftUp.{v} X).toCatHom

private theorem down_comp_up (X : SSet.{u}) :
    homotopyCategoryULiftDown.{v} X ⋙ homotopyCategoryULiftUp.{v} X = 𝟭 _ :=
  Functor.ext_of_iso (homotopyCategoryULiftEquivalence.{v} X).unitIso.symm (fun _ ↦ rfl)
    (fun _ ↦ rfl)

private theorem up_comp_down (X : SSet.{u}) :
    homotopyCategoryULiftUp.{v} X ⋙ homotopyCategoryULiftDown.{v} X = 𝟭 _ :=
  Functor.ext_of_iso (homotopyCategoryULiftEquivalence.{v} X).counitIso (fun _ ↦ rfl)
    (fun _ ↦ rfl)

/-- The homotopy category of the universe lift of a simplicial set is the universe lift of its
homotopy category. -/
@[expose] def hoULiftIsoApp (X : SSet.{u}) :
    hoFunctor.obj ((SSet.uliftFunctor.{v, u}).obj X) ≅ uliftFunctor.{v}.obj (hoFunctor.obj X) where
  hom := hoULiftHom X
  inv := hoULiftInv X
  hom_inv_id := by
    apply Cat.Hom.ext
    change homotopyCategoryULiftDown.{v} X ⋙ (CatULift.upFunctor.{v} ⋙ CatULift.downFunctor) ⋙
      homotopyCategoryULiftUp.{v} X = _
    rw [CatULift.upFunctor_comp_downFunctor, Functor.id_comp, down_comp_up]
    rfl
  inv_hom_id := by
    apply Cat.Hom.ext
    change CatULift.downFunctor.{v} ⋙ (homotopyCategoryULiftUp.{v} X ⋙
      homotopyCategoryULiftDown.{v} X) ⋙ CatULift.upFunctor = _
    rw [up_comp_down, Functor.id_comp, CatULift.downFunctor_comp_upFunctor]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem mapHomotopyCategory_comp_down {X Y : SSet.{u}} (f : X ⟶ Y) :
    mapHomotopyCategory ((SSet.uliftFunctor.{v, u}).map f) ⋙ homotopyCategoryULiftDown.{v} Y =
      homotopyCategoryULiftDown.{v} X ⋙ mapHomotopyCategory f := by
  refine Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) ?_
  intro x y e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The homotopy category functor commutes with universe lift. -/
@[expose] def hoFunctorULiftIso :
    SSet.uliftFunctor.{v, u} ⋙ hoFunctor.{max u v} ≅ hoFunctor.{u} ⋙ uliftFunctor.{v, u} :=
  NatIso.ofComponents hoULiftIsoApp.{v, u} (by
    intro X Y f
    apply Cat.Hom.ext
    change mapHomotopyCategory ((SSet.uliftFunctor.{v, u}).map f) ⋙
        homotopyCategoryULiftDown.{v} Y ⋙ CatULift.upFunctor.{v} =
      (homotopyCategoryULiftDown.{v} X ⋙ CatULift.upFunctor.{v}) ⋙
        CatULift.downFunctor.{v} ⋙ mapHomotopyCategory f ⋙ CatULift.upFunctor.{v}
    rw [← Functor.assoc, mapHomotopyCategory_comp_down]
    rfl)

instance : PreservesColimitsOfSize.{u, u} (SSet.uliftFunctor.{v, u}) where
  preservesColimitsOfShape {J} _ := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance

/-- The universe lift of small categories preserves small colimits. -/
instance uliftFunctor_preservesColimits : PreservesColimitsOfSize.{u, u} uliftFunctor.{v, u} where
  preservesColimitsOfShape {J} _ := ⟨fun {D} ↦ by
    let K := D ⋙ nerveFunctor
    have : PreservesColimit K (hoFunctor ⋙ uliftFunctor.{v, u}) :=
      preservesColimit_of_natIso K hoFunctorULiftIso
    have : PreservesColimit (D ⋙ nerveFunctor ⋙ hoFunctor) uliftFunctor.{v, u} :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves hoFunctor (colimit.isColimit K))
        (isColimitOfPreserves (hoFunctor ⋙ uliftFunctor.{v, u}) (colimit.isColimit K))
    exact preservesColimit_of_iso_diagram uliftFunctor.{v, u}
      (Functor.isoWhiskerLeft D (asIso nerveAdjunction.counit))⟩

end Cat

end

end HigherToposTheory
