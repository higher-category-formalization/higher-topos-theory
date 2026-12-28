module

public import HigherToposTheory.Chapter7.WielandLiftBase

public section

open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleLift
open ShuffleBasis Exchange

variable {A : Target} {P : Data A} {n : ℕ}

/-- Once two levels commute with the differential, the next complementary
boundaries map to positive cycles and hence admit primitives. -/
theorem fillable_succ (u : Level P n) (v : Level P (n+1)) (h : Links u v) : Fillable v := by
  intro j
  apply P.fill n
  unfold Links at h
  rw [Category.assoc, Category.assoc, h, C.d_comp_d_assoc, zero_comp, comp_zero]

end HigherToposTheory.WielandTower.ShuffleLift
