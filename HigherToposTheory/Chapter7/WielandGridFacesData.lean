module

public import HigherToposTheory.Chapter7.WielandGridPathData

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridFaces

open GridPath

variable {p q : ℕ}

/-- The right coordinate at vertex `i` occurs only once along the path. -/
@[expose] def Single (a : Grid p (q + 1)) (i : Fin (p + q + 2)) : Prop :=
  ∀ j, j ≠ i → a.R j ≠ a.R i

/-- Deleting vertex `i` gives the path `b` in the right face omitting `k`. -/
@[expose] def Fits (a : Grid p (q + 1)) (i : Fin (p + q + 2)) (b : Grid p q)
    (k : Fin (q + 2)) : Prop :=
  a.R i = k ∧
    (∀ j : Fin (p + q + 1), a.L (i.succAbove j) = b.L j) ∧
    (∀ j : Fin (p + q + 1), a.R (i.succAbove j) = k.succAbove (b.R j))

/-- Exactly the vertices before position `i` have right coordinate below `k`. -/
@[expose] def Cut (b : Grid p q) (k : Fin (q + 2)) (i : Fin (p + q + 2)) : Prop :=
  ∀ j : Fin (p + q + 1), j.val < i.val ↔ (b.R j).val < k.val

/-- A grid path marked at a vertex whose right coordinate occurs only once. -/
abbrev Mark (p q : ℕ) := {t : Grid p (q + 1) × Fin (p + q + 2) // Single t.1 t.2}

end HigherToposTheory.WielandTower.GridFaces
