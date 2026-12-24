module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``coendPairDiagram, ``coendPairDiagramMapLeft, ``coendPairDiagramMapRight,
    ``coendPairDiagramBifunctor, ``diagramCoend, ``freeCoendPushoutProductIso,
    ``diagramCoend_isLeftQuillenBifunctor, ``exists_diagramCoend_leftQuillenBifunctor,
    ``IsLeftQuillenBifunctor]

/-! The coend bifunctor unfolds to the literal coend from importing `module` files. -/

section Exposed

open CategoryTheory Functor Limits Opposite

universe u a b c

variable {J : Type u} [SmallCategory J]
  {A : Type a} [Category.{u} A] {B : Type b} [Category.{u} B]
  {C : Type c} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
  (T : A ⥤ B ⥤ C) (F F' : J ⥤ A) (G G' : Jᵒᵖ ⥤ B)

example : ((diagramCoend T).obj F).obj G = coend (coendPairDiagram T F G) := rfl

noncomputable example (j : J) : (T.obj (F.obj j)).obj (G.obj (op j)) ⟶ ((diagramCoend T).obj F).obj G :=
  coend.ι (coendPairDiagram T F G) j

example (f : F ⟶ F') :
    ((diagramCoend T).map f).app G = coend.map (coendPairDiagramMapLeft T f G) := rfl

example (g : G ⟶ G') :
    ((diagramCoend T).obj F).map g = coend.map (coendPairDiagramMapRight T F g) := rfl

example (f : F ⟶ F') (j : J) :
    (coendPairDiagramMapLeft T f G).app (op j) = whiskerRight f (T.flip.obj (G.obj (op j))) :=
  rfl

end Exposed
