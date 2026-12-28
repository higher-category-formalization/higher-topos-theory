module

public import HigherToposTheory.Chapter7.WielandGridBoundaryCast

/-!
# Exchanging the factors of a weighted shuffle sum
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridBoundary

open GridPath

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Reversing the weight and the simplices exchanges the two grid projections. -/
theorem read_swap (w : Weight X Y) (u : X _⦋p⦌) (v : Y _⦋q⦌) (a : Grid q p) :
    read (p := q) (q := p) (rev w) v u a =
      read (p := p) (q := q) w u v (GridPartition.swap a) :=
  eval_cast (Nat.add_comm q p) w u v (right a) (left a)
    (left (GridPartition.swap a)) (right (GridPartition.swap a)) (fun _ => rfl) (fun _ => rfl)

/-- Exchanging the factors preserves the sum over all shuffles. -/
theorem sum_swap (w : Weight X Y) (u : X _⦋p⦌) (v : Y _⦋q⦌) :
    (∑ a : Grid q p, read (p := q) (q := p) (rev w) v u a) =
      ∑ a : Grid p q, read (p := p) (q := q) w u v a :=
  let e : Grid q p ≃ Grid p q :=
    ⟨GridPartition.swap, GridPartition.swap, fun _ => rfl, fun _ => rfl⟩
  Fintype.sum_equiv e _ _ (read_swap w u v)

end HigherToposTheory.WielandTower.GridBoundary
