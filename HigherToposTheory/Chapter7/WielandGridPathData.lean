module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Grid paths for products of simplices

A shuffle of the two factors traces a monotone path through the grid of vertices.
The sum of the coordinates records the position along the path.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPath

/-- A path from `(0, 0)` to `(p, q)` taking one unit step at a time. -/
structure Grid (p q : ℕ) where
  L : Fin (p + q + 1) → Fin (p + 1)
  R : Fin (p + q + 1) → Fin (q + 1)
  ml : Monotone L
  mr : Monotone R
  total : ∀ i, (L i).val + (R i).val = i.val

variable {p q : ℕ}

@[ext]
lemma Grid.ext {a b : Grid p q} (eL : ∀ i, a.L i = b.L i) (eR : ∀ i, a.R i = b.R i) :
    a = b := by
  cases a
  cases b
  congr
  · exact funext eL
  · exact funext eR

/-- The two paths agree after deleting the vertex at position `i`. -/
@[expose] def Same (a b : Grid p q) (i : Fin (p + q + 1)) : Prop :=
  ∀ j, j ≠ i → a.L j = b.L j ∧ a.R j = b.R j

noncomputable instance : Fintype (Grid p q) :=
  Fintype.ofInjective (fun a : Grid p q => (a.L, a.R)) fun _ _ h =>
    Grid.ext (congrFun (congrArg Prod.fst h)) (congrFun (congrArg Prod.snd h))

end HigherToposTheory.WielandTower.GridPath
