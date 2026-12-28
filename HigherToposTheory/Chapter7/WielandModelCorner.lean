module

public import HigherToposTheory.Chapter7.WielandModelBase

public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp

/-- The collapse to the first vertex factors through the point. -/
theorem collapse_factor (m : SimplexCategory) :
    collapse m = SimplexCategory.const m ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ m 0 :=
  SimplexCategory.const_fac_thru_zero m m 0

/-- A degree-zero map killed by projection to the point is killed by the collapse. -/
theorem projection_kernel (m : SimplexCategory) {V : ModuleCat.{0} (ZMod 2)}
    (z : V ⟶ (T m).X 0) (hz : z ≫ (Tmap (SimplexCategory.const m ⦋0⦌ 0)).f 0 = 0) :
    z ≫ (Tmap (collapse m)).f 0 = 0 := by
  rw [collapse_factor, Tmap_comp, HomologicalComplex.comp_f, ← Category.assoc, hz, zero_comp]

end HigherToposTheory.WielandTower.FourOp
