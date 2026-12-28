module

public import HigherToposTheory.Chapter7.WielandGridPartitionTranspose

/-!
# Exchanging the two families of boundary faces

Transposition identifies left boundary faces with right boundary faces of
the transposed grid, so either family can be used to index a boundary sum.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPartition

open GridPath

/-- Restrict transposition to flags whose marked coordinate occurs only once. -/
public def exchange (p q : ℕ) : {t : Flag p q // LoneL t} ≃ {t : Flag q p // LoneR t} :=
  (transpose p q).subtypeEquiv fun t => (trans_side t).symm

variable {p q : ℕ}

/-- Forgetting the left boundary condition commutes with transposition. -/
public theorem exchange_val (t : {t : Flag p q // LoneL t}) :
    (exchange p q t).val = transpose p q t.val := by
  rfl

/-- Forgetting the right boundary condition commutes with inverse transposition. -/
public theorem exchange_symm_val (t : {t : Flag q p // LoneR t}) :
    ((exchange p q).symm t).val = (transpose p q).symm t.val := by
  rfl

end HigherToposTheory.WielandTower.GridPartition
