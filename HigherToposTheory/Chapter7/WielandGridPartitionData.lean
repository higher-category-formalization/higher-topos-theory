module

public import HigherToposTheory.Chapter7.WielandGridPathApplication

/-!
# Marked shuffle paths

The shuffle pairing changes the path while keeping the index of the deleted
vertex. A fixed face omits a vertex in at least one coordinate projection.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPartition

open GridPath

/-- A shuffle path with a marked vertex. -/
public abbrev Flag (p q : ℕ) := Grid p q × Fin (p + q + 1)

variable {p q : ℕ}

/-- Only the marked vertex has its left coordinate. -/
@[expose] public def LoneL (t : Flag p q) : Prop :=
  ∀ j, j ≠ t.2 → t.1.L j ≠ t.1.L t.2

/-- Only the marked vertex has its right coordinate. -/
@[expose] public def LoneR (t : Flag p q) : Prop :=
  ∀ j, j ≠ t.2 → t.1.R j ≠ t.1.R t.2

/-- Flip the path at the marked vertex and retain the mark. -/
@[expose] public noncomputable def changeCorner (t : Flag p q) : Flag p q :=
  (GridPath.flip t.1 t.2, t.2)

/-- The pairing of marked paths is involutive. -/
public theorem twice_change (t : Flag p q) : changeCorner (changeCorner t) = t :=
  Prod.ext (twice t.1 t.2) rfl

/-- At a fixed mark, at least one coordinate occurs only once. -/
public theorem sides (t : Flag p q) (h : changeCorner t = t) : LoneL t ∨ LoneR t :=
  missing t.1 t.2 (congrArg Prod.fst h)

end HigherToposTheory.WielandTower.GridPartition
