module

public import HigherToposTheory.Chapter7.WielandGridPartitionRigid
public import HigherToposTheory.Chapter7.WielandGridPartitionDisjoint
public import HigherToposTheory.Chapter7.WielandGridPartitionSubtype
public import HigherToposTheory.Chapter7.WielandGridPartitionCancel
public import HigherToposTheory.Chapter7.WielandGridPartitionSum

/-!
# The two boundary contributions of a shuffle

Interior corners cancel in pairs. Every remaining vertex misses a value
in exactly one projection, so the two boundary sums have no overlap.
-/

public section

namespace HigherToposTheory.WielandTower.GridPartition

variable {p q : ℕ}

/-- A marked vertex survives the pairing precisely when one coordinate is unique. -/
theorem fixed_iff (t : Flag p q) : changeCorner t = t ↔ LoneL t ∨ LoneR t :=
  ⟨sides t, rigid t⟩

open scoped Classical in
/-- Transposition lets both boundary terms use the right-face reindexing. -/
theorem boundary_sum (h : 0 < p + q) (f : Flag p q → ZMod 2)
    (he : ∀ t, f (changeCorner t) = f t) :
    ∑ t, f t =
      (∑ t : {t : Flag q p // LoneR t}, f ((transpose p q).symm t.val)) +
      ∑ t : {t : Flag p q // LoneR t}, f t.val := by
  rw [sum_fixed f changeCorner twice_change he,
    sum_split f _ LoneL LoneR fixed_iff (exclusive h)]
  congr 1
  exact Fintype.sum_equiv (exchange p q) _ _ fun t => by
    rw [exchange_val, Equiv.symm_apply_apply]

end HigherToposTheory.WielandTower.GridPartition
