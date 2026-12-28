module

public import HigherToposTheory.Chapter7.WielandGridFacesData
import LeanFormalizations.Quasicategories.OrdinalSumCuts

/-! # The unique insertion position for a right face of a grid path -/

public section

open CategoryTheory SSet Simplicial
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.WielandTower.GridFaces

open GridPath

variable {p q : ℕ}

/-- View the right coordinate as landing in two consecutive blocks split at `k`. -/
private def splitRight (b : Grid p q) (k : Fin (q + 2)) :
    Fin (p + q + 1) →o Fin (k.val + (q + 1 - k.val)) where
  toFun j := Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)).symm (b.R j)
  monotone' _ _ h := b.mr h

/-- The vertices with right coordinate below `k` form an initial segment. -/
theorem cut_exists (b : Grid p q) (k : Fin (q + 2)) : ∃ i, Cut b k i :=
  ⟨_, OrdinalSum.cut_spec (splitRight b k)⟩

/-- The right face index determines the insertion position uniquely. -/
theorem cut_unique {b : Grid p q} {k : Fin (q + 2)} {i j}
    (hi : Cut b k i) (hj : Cut b k j) : i = j :=
  (OrdinalSum.cut_unique (splitRight b k) i hi).trans
    (OrdinalSum.cut_unique (splitRight b k) j hj).symm

end HigherToposTheory.WielandTower.GridFaces
