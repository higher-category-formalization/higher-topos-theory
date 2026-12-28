module

public import HigherToposTheory.Chapter7.WielandGridCycleData
public import HigherToposTheory.Chapter7.WielandGridPartitionApplication
public import HigherToposTheory.Chapter7.WielandGridFacesApplication

/-!
# Mod-two weights on shuffles and their faces
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.GridBoundary

open GridPath GridCycle GridPartition

/-- A mod-two function on product simplices in each degree. -/
abbrev Weight (X Y : SSet.{0}) := ∀ n : ℕ, (X ⊗ Y) _⦋n⦌ → ZMod 2

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Exchange the factors of a weight. -/
@[expose] def rev (w : Weight X Y) : Weight Y X := fun n z => w n (z.2, z.1)

/-- Evaluate the weight on the face obtained by deleting the marked vertex. -/
@[expose] def term (w : Weight X Y) (u : X _⦋p⦌) (v : Y _⦋q + 1⦌)
    (t : Flag p (q + 1)) : ZMod 2 :=
  w (p + q) ((X ⊗ Y).δ t.2 (shuffle (p := p) (q := q + 1) u v t.1))

/-- Evaluate the weight on the shuffle selected by a grid path. -/
@[expose] def read (w : Weight X Y) (u : X _⦋p⦌) (v : Y _⦋q⦌)
    (a : Grid p q) : ZMod 2 :=
  w (p + q) (shuffle (p := p) (q := q) u v a)

end HigherToposTheory.WielandTower.GridBoundary
