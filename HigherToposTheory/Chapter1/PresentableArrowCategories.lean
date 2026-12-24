module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Arrow categories of presentable categories

Colimits in the category of arrows of `C` are formed at the source and at the target. We record what
the accessibility arguments of
[HTT §A.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=836) use from this.

* `preservesColimitsOfShape_mapArrow`: if a functor preserves colimits of some shape, then so does
  the induced functor on arrows.
* `mapArrow_isCardinalAccessible`: the functor on arrows induced by a `κ`-accessible functor is
  `κ`-accessible.
* `isLocallyPresentable_arrow`: the category of arrows of a locally presentable category is locally
  presentable.
-/

public section

open CategoryTheory Limits

universe w v v' u u'

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- If `F` preserves colimits of shape `J`, then so does the induced functor on arrows. -/
theorem preservesColimitsOfShape_mapArrow (F : C ⥤ D) {J : Type*} [Category* J]
    [HasColimitsOfShape J C] [PreservesColimitsOfShape J F] :
    PreservesColimitsOfShape J F.mapArrow :=
  ⟨fun {_} ↦ ⟨fun {_} h ↦ ⟨Comma.fstSndJointlyReflectColimit
    (isColimitOfPreserves F (isColimitOfPreserves Arrow.leftFunc h))
    (isColimitOfPreserves F (isColimitOfPreserves Arrow.rightFunc h))⟩⟩⟩

/-- The functor on arrows induced by a `κ`-accessible functor is `κ`-accessible. -/
theorem mapArrow_isCardinalAccessible [HasColimitsOfSize.{w, w} C]
    (F : C ⥤ D) (κ : Cardinal.{w}) [Fact κ.IsRegular] [F.IsCardinalAccessible κ] :
    F.mapArrow.IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ :=
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    preservesColimitsOfShape_mapArrow F

/-- The category of arrows of a locally presentable category is locally presentable. -/
theorem isLocallyPresentable_arrow (C : Type u) [Category.{v} C] [IsLocallyPresentable.{w} C] :
    IsLocallyPresentable.{w} (Arrow C) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  let : HasColimitsOfSize.{w, w} (Arrow C) := ⟨fun _ _ ↦ Arrow.hasColimitsOfShape⟩
  let : IsCardinalLocallyPresentable (Arrow C) κ := {}
  exact ⟨κ, inferInstance, inferInstance⟩

end HigherToposTheory
