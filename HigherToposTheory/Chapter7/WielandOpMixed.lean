module

public import HigherToposTheory.Chapter7.WielandOpBase

public section

open CategoryTheory SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

/-- After transporting degrees, the mixed term is the source differential
followed by the operation and the target differential. -/
theorem mixed {k : ℕ} (z : Raw (k+1)) (m : SimplexCategory) (i : ℕ) :
    lower z m (i+1) ≫ (T m).d (k+(i+1)) (k+i) =
      (K.obj m).d (i+1) i ≫ z m i ≫ (T m).d (k+1+i) (k+i) := by
  rw [lower, Category.assoc, Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]

end HigherToposTheory.WielandTower.FourOp
