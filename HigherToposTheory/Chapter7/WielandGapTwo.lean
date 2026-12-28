module

public import HigherToposTheory.Chapter7.WielandPairProfile
public import HigherToposTheory.Chapter7.WielandTriangleRows
public import HigherToposTheory.Chapter7.WielandQuadrangleRows

/-!
# Pair profiles at distance two

For the row test of HTT Warning 7.2.2.31, a four-cycle relates the two
pairs of terms left over from the triangle equations at gaps of length two.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

/-- All pairs of positions at distance two have the same evaluation. -/
theorem RowTest.gap_two {n : ℕ} {F : (Fin (n + 2) → ZMod 2) → ZMod 2}
    (h : RowTest F) (i : ℕ) (hi : i + 2 < n + 2) :
    F (pairProfile i (i + 2)) = F (pairProfile 0 2) := by
  have square :
      F (pairProfile 0 (n + 1)) + F (pairProfile 0 (i + 1)) +
        F (pairProfile 1 (n + 1)) + F (pairProfile 0 (i + 2)) = 0 :=
    h.quad 0 1 (i + 2) (n + 2) (by decide) (by omega) hi (by omega)
  have base := h.triangle 0 2 (n + 2) (by decide) (by omega) (by omega)
  have shifted := h.triangle 0 (i + 1) (i + 3) (by omega) (by omega) (by omega)
  have cancel (x y : ZMod 2) (e : x + y = 0) : x = y := by
    rwa [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  rw [add_assoc] at shifted
  calc
    _ = F (pairProfile 0 (i + 2)) + F (pairProfile 0 (i + 1)) := cancel _ _ shifted
    _ = F (pairProfile 1 (n + 1)) + F (pairProfile 0 (n + 1)) := by
      apply cancel
      exact Eq.trans (by ac_rfl) square
    _ = _ := cancel _ _ base

end HigherToposTheory.WielandTower
