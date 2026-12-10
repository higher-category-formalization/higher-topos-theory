module

public import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.Order.Fin.Basic

/-!
# The category of functors

Mathlib's functor category realizes HTT Example 1.1.1.3. The checks below
identify its morphisms, naturality equations, and componentwise operations.
-/

open CategoryTheory

universe u₁ u₂ v₁ v₂

namespace HigherToposTheory

section

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
variable {F G H : C ⥤ D}

example : (F ⟶ G) = NatTrans F G := rfl

example (α : F ⟶ G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ α.app Y = α.app X ≫ G.map f :=
  α.naturality f

example (X : C) : (𝟙 F : F ⟶ F).app X = 𝟙 (F.obj X) :=
  NatTrans.id_app F X

example (α : F ⟶ G) (β : G ⟶ H) (X : C) :
    (α ≫ β).app X = α.app X ≫ β.app X :=
  NatTrans.comp_app α β X

end

private def constZero : Fin 2 ⥤ Fin 2 := (Functor.const _).obj 0
private def constOne : Fin 2 ⥤ Fin 2 := (Functor.const _).obj 1

-- The two constant functors on the walking arrow admit a transformation in
-- one direction only.
example : Nonempty (constZero ⟶ constOne) ∧ ¬ Nonempty (constOne ⟶ constZero) := by
  constructor
  · exact ⟨{
      app := fun _ ↦ homOfLE (show (0 : Fin 2) ≤ 1 by decide)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩
  · rintro ⟨α⟩
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (α.app 0))

end HigherToposTheory
