module

public import HigherToposTheory.Chapter7.WielandDuplicateLevel
import HigherToposTheory.Chapter7.WielandTupleJoin

/-!
# Reachability under duplication

In the tuple square calculation for the Wieland example, splitting a selected
power into two equal halves lowers its height by one in both copies.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

variable {n k D E : ℕ} {s : Finset (Fin n)}

/-- A square preserves positivity at the labels to be duplicated. -/
theorem Reaches.dupGood {x y : Fin n → ℕ} (h : Reaches x y) (hx : DupGood s x) :
    DupGood s y :=
  fun i hi => (hx i hi).trans_le (h.le i)

/-- Duplication preserves and reflects the terms contributing to a tuple square. -/
theorem reaches_dupLevel_iff (hs : s.card = k) {x : Level n D} {y : Level n E}
    (hx : DupGood s x.val) (hy : DupGood s y.val) :
    Reaches (dupLevel s hs x hx).val (dupLevel s hs y hy).val ↔ Reaches x.val y.val := by
  have lower (i : Fin n) (hi : i ∈ s) :
      (y.val i - 1 = x.val i - 1 ∨ y.val i - 1 = x.val i - 1 + 1) ↔
        (y.val i = x.val i ∨ y.val i = x.val i + 1) := by
    have := hx i hi
    have := hy i hi
    omega
  unfold dupLevel dupValues
  rw [reaches_append_iff]
  have first :
      Reaches (fun i => if i ∈ s then x.val i - 1 else x.val i)
        (fun i => if i ∈ s then y.val i - 1 else y.val i) ↔ Reaches x.val y.val := by
    apply forall_congr'
    intro i
    dsimp only
    split_ifs with hi
    · exact lower i hi
    · rfl
  rw [first, and_iff_left_iff_imp]
  intro h j
  exact (lower _ (s.orderEmbOfFin_mem hs j)).mpr (h _)

end HigherToposTheory.WielandUnstableSquares
