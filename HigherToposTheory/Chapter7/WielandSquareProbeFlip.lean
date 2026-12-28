module

public import HigherToposTheory.Chapter7.WielandSquareProbePaths

/-!
# Pairing faces of the six (2,2)-shuffles

Swapping two different consecutive steps changes only the intermediate
vertex. Deleting that vertex gives the same face of the product simplex.
-/

public section

namespace HigherToposTheory.WielandTower.SquareProbe

/-- Swap the steps on either side of the deleted vertex. Endpoints and
pairs of equal steps are fixed. The paths are numbered in the order
XXYY, XYXY, XYYX, YXXY, YXYX, YYXX. -/
@[expose] def flip (i : Fin 6 × Fin 5) : Fin 6 × Fin 5 :=
  match i.2.val, i.1.val with
  | 1, 1 => (3, 1)
  | 1, 3 => (1, 1)
  | 1, 2 => (4, 1)
  | 1, 4 => (2, 1)
  | 2, 0 => (1, 2)
  | 2, 1 => (0, 2)
  | 2, 4 => (5, 2)
  | 2, 5 => (4, 2)
  | 3, 1 => (2, 3)
  | 3, 2 => (1, 3)
  | 3, 3 => (4, 3)
  | 3, 4 => (3, 3)
  | _, _ => i

theorem involutive : Function.Involutive flip := by
  exact show ∀ i, flip (flip i) = i by decide

open CategoryTheory SSet Simplicial MonoidalCategory

private theorem faces (i : Fin 6 × Fin 5) :
    SimplexCategory.δ (flip i).2 ≫ L (flip i).1 = SimplexCategory.δ i.2 ≫ L i.1 ∧
    SimplexCategory.δ (flip i).2 ≫ R (flip i).1 = SimplexCategory.δ i.2 ≫ R i.1 := by
  revert i
  decide

/-- The paired faces coincide for arbitrary input simplices. -/
theorem same {X Y : SSet.{0}} (u : X _⦋2⦌) (v : Y _⦋2⦌) (i : Fin 6 × Fin 5) :
    (X ⊗ Y).δ (flip i).2 (shuffle u v (flip i).1) = (X ⊗ Y).δ i.2 (shuffle u v i.1) := by
  apply Prod.ext
  · simpa only [op_comp, Functor.map_comp_apply] using!
      congrArg (fun p : ⦋3⦌ ⟶ ⦋2⦌ => X.map p.op u) (faces i).1
  · simpa only [op_comp, Functor.map_comp_apply] using!
      congrArg (fun p : ⦋3⦌ ⟶ ⦋2⦌ => Y.map p.op v) (faces i).2

end HigherToposTheory.WielandTower.SquareProbe
