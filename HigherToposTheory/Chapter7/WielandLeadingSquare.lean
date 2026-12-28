module

public import HigherToposTheory.Chapter7.WielandAdemAt
public import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Extracting the leading square from one Adem relation

In the nonpower induction for HTT Warning 7.2.2.31, the input class is itself
a square. Only the relation at that class is needed to isolate the leading term.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- For a split with leading coefficient one, membership of the left side and
all positive-index composites implies membership of the zero-index composite. -/
public theorem leading_square {M : SquareAction} {n r s : ℕ}
    (hr : 0 < r) (hs : 2 * r ≤ s) (hc : ((s - 1).choose r : ZMod 2) = 1)
    (y : M.grade n) (h : M.AdemAt r s n y)
    (P : Submodule (ZMod 2) (M.grade (n + s + r)))
    (hleft : M.sq r (n + s) (M.sq s n y) ∈ P)
    (htail : ∀ t : ℕ, 0 < t → ∀ _ht : 2 * t ≤ r,
      M.composite (r + s - t) t n (n + s + r) (by omega) y ∈ P) :
    M.composite (r + s) 0 n (n + s + r) (by omega) y ∈ P := by
  -- The split bounds are part of the induction interface. The equality alone
  -- already supplies the range of the summation.
  have _ := And.intro hr hs
  unfold SquareAction.AdemAt at h
  rw [h, Fin.sum_univ_succ] at hleft
  simp only [Fin.val_zero, Nat.sub_zero, Nat.mul_zero, hc, one_smul] at hleft
  refine (P.add_mem_iff_left ?_).mp hleft
  refine P.sum_mem fun t _ => P.smul_mem _ ?_
  exact htail (t.val + 1) (Nat.succ_pos _) (by omega)

end HigherToposTheory.WielandTower
