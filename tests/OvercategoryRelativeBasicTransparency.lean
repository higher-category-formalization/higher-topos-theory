module
import HigherToposTheory.Chapter2.OvercategoryRelativeBasic

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.OvercategoryRelativeBasicTransparencyTests

universe u

/-- The ordinary import offers the reduction used by OvercategoryRightFibration. -/
example {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialOvercategoryProjection p =
      simplicialJoinInl (simplicialOvercategory p) K ≫
        (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val := rfl

/-- Restriction still unfolds using an ordinary public import as in OvercategoryFiberPushouts. -/
example {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (hi : i ≫ p = r) :
    simplicialOvercategoryRestrict i hi =
      simplicialOvercategoryChange p i (𝟙 C) (by simpa only [Category.comp_id] using hi) := by
  rw [simplicialOvercategoryRestrict]

/-- The same ordinary import preserves definitional equality without unfolding tactics. -/
example {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (hi : i ≫ p = r) :
    simplicialOvercategoryRestrict i hi =
      simplicialOvercategoryChange p i (𝟙 C) (by simpa only [Category.comp_id] using hi) := rfl

end HigherToposTheory.OvercategoryRelativeBasicTransparencyTests
