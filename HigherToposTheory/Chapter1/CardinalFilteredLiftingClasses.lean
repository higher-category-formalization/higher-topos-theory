module

public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.Presentable.Comma

/-! # Right lifting classes and cardinal-filtered colimits

The right lifting class of a family with `κ`-presentable endpoints is closed under
`κ`-filtered colimits in the arrow category. This is Low, *The heart of a
combinatorial model category*, Lemma 4.2.
-/

@[expose] public section

open CategoryTheory Limits

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

/-- A square from a generating arrow to a `κ`-filtered colimit of right lifting maps
factors through one stage in the arrow category, where it acquires a lift. -/
theorem isClosedUnderColimitsOfShape_rlp_of_isCardinalPresentable
    (G : MorphismProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits C κ]
    (hsource : ∀ a : G.toSet, IsCardinalPresentable a.1.left κ)
    (htarget : ∀ a : G.toSet, IsCardinalPresentable a.1.right κ)
    (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] :
    ObjectProperty.IsClosedUnderColimitsOfShape (fun p : Arrow C ↦ G.rlp p.hom) J := by
  constructor
  rintro p ⟨d⟩ X Y i hi
  let : IsCardinalPresentable X κ := hsource ⟨Arrow.mk i, hi⟩
  let : IsCardinalPresentable Y κ := htarget ⟨Arrow.mk i, hi⟩
  let : IsCardinalPresentable (Arrow.mk i) κ :=
    Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) i
  constructor
  intro f g sq
  let a : Arrow.mk i ⟶ p := Arrow.homMk f g sq.w
  obtain ⟨j, b, hb⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ d.isColimit a
  have liftAtStage := (d.prop_diag_obj j i hi).sq_hasLift
    (show CommSq b.left i (d.diag.obj j).hom b.right from ⟨b.w⟩)
  obtain ⟨lift⟩ := liftAtStage.exists_lift
  have hleft : b.left ≫ (d.ι.app j).left = f := congrArg CommaMorphism.left hb
  have hright : b.right ≫ (d.ι.app j).right = g := congrArg CommaMorphism.right hb
  have hcomm : (d.ι.app j).left ≫ p.hom =
      (d.diag.obj j).hom ≫ (d.ι.app j).right := (d.ι.app j).w
  refine CommSq.HasLift.mk' ⟨lift.l ≫ (d.ι.app j).left, ?_, ?_⟩
  · rw [← Category.assoc, lift.fac_left, hleft]
  · rw [Category.assoc, hcomm, ← Category.assoc, lift.fac_right, hright]

end HigherToposTheory
