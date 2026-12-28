module

public import HigherToposTheory.Chapter7.WielandGridBoundaryCast
import all HigherToposTheory.Chapter7.WielandGridPartitionTranspose

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridBoundary

open GridPath GridPartition

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Transposing a marked shuffle preserves the weight of its face when the
arguments of the weight are exchanged. -/
theorem term_swap (w : Weight X Y) (u : X _⦋p + 1⦌) (v : Y _⦋q + 1⦌)
    (t : Flag (q + 1) (p + 1)) :
    term (p := p + 1) (q := q) w u v ((transpose (p + 1) (q + 1)).symm t) =
      term (p := q + 1) (q := p) (rev w) v u t := by
  let s := (transpose (p + 1) (q + 1)).symm t
  have e : p + 1 + q = q + 1 + p := by omega
  simpa only [op_comp, Functor.map_comp_apply] using!
    eval_cast e w u v
      (SimplexCategory.δ s.2 ≫ left s.1) (SimplexCategory.δ s.2 ≫ right s.1)
      (SimplexCategory.δ t.2 ≫ right t.1) (SimplexCategory.δ t.2 ≫ left t.1)
      (fun j => congrArg t.1.R (succ_cast e s.2 j))
      (fun j => congrArg t.1.L (succ_cast e s.2 j))

end HigherToposTheory.WielandTower.GridBoundary
