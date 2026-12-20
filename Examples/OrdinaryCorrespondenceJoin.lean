module

import HigherToposTheory.Chapter2.OrdinaryCorrespondenceJoin

/-!
Boolean negation survives the comparison on the left, and its composite with
the mixed arrow is carried to the actual join edge over `0 ⟶ 1`.
-/

open CategoryTheory
open HigherToposTheory.OrdinaryCorrespondence

namespace HigherToposTheory.Examples.OrdinaryCorrespondenceJoin

private abbrev M := onePoint (Type 0) (Type 0)
private abbrev toJoin := onePointToJoin (Type 0) (Type 0)
private abbrev fromJoin := joinToOnePoint (Type 0) (Type 0)
private abbrev leftBool : Collage M := Sum.inl Bool
private abbrev rightUnit : Collage M := Sum.inr Unit
private def toggle : Bool ⟶ Bool := TypeCat.ofHom not
private abbrev leftToggle : leftBool ⟶ leftBool := toggle
private abbrev mixed : leftBool ⟶ rightUnit := onePointEdge Bool Unit

example : toJoin.map leftToggle ≠ 𝟙 (Join.left (D := Type 0) Bool) := by
  intro h
  have h' : (Join.inclLeft (Type 0) (Type 0)).map toggle = 𝟙 _ := h
  have h'' : toggle = 𝟙 Bool :=
    (Join.inclLeft (Type 0) (Type 0)).map_injective (by rwa [Functor.map_id])
  exact Bool.false_ne_true (congrArg (fun f : Bool ⟶ Bool => f false) h'').symm

example :
    toJoin.map (leftToggle ≫ mixed) = Join.edge (C := Type 0) (D := Type 0) Bool Unit ∧
    fromJoin.map ((Join.inclLeft (Type 0) (Type 0)).map toggle ≫ Join.edge Bool Unit) = mixed := by
  constructor
  · rw [Functor.map_comp, onePointToJoin_map_left, onePointToJoin_map_edge]
    rfl
  · let f : Join.left (D := Type 0) Bool ⟶ Join.left (D := Type 0) Bool :=
      (Join.inclLeft (Type 0) (Type 0)).map toggle
    exact (fromJoin.map_comp f (Join.edge Bool Unit)).trans (by rfl)

example :
    ((onePointJoinEquivalence (Type 0) (Type 0)).functor ⋙ joinProjection (Type 0) (Type 0)).obj
      leftBool = 0 ∧
    (joinProjection (Type 0) (Type 0)).map (toJoin.map mixed) =
      homOfLE (show (0 : Fin 2) ≤ 1 by decide) :=
  ⟨congrArg (fun F : Collage M ⥤ Fin 2 => F.obj leftBool) (onePointJoinEquivalence_over _ _),
    joinProjection_map_edge _ _ Bool Unit⟩

example :
    (((leftFiberEquivalence M).trans (onePointJoinFiberEquivalence _ _ 0)).functor.obj Bool).obj =
      Join.left Bool ∧
    (((rightFiberEquivalence M).trans (onePointJoinFiberEquivalence _ _ 1)).functor.obj Unit).obj =
      Join.right Unit :=
  ⟨rfl, rfl⟩

end HigherToposTheory.Examples.OrdinaryCorrespondenceJoin
