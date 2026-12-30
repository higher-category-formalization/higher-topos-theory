module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The ordinary pullback in Quillen's Theorem A

In [HTT Corollary 4.1.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=256),
the category over an object `d` of the target of `F` is the strict pullback of
`F` along the projection from the category of arrows under `d`. Its comma
presentation has objects `(c, d ⟶ F.obj c)`.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) (d : D)

private theorem under_hom_congr {a b : Under d} (h : a = b) :
    a.hom ≫ eqToHom (congrArg Comma.right h) = b.hom := by
  subst b
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem structuredArrow_functor_ext {T : Type u} [Category.{u} T]
    {L M : T ⥤ StructuredArrow d F}
    (hp : L ⋙ StructuredArrow.proj d F = M ⋙ StructuredArrow.proj d F)
    (hu : L ⋙ StructuredArrow.toUnder d F = M ⋙ StructuredArrow.toUnder d F) : L = M := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro t
    apply StructuredArrow.obj_ext _ _ (Functor.congr_obj hp t)
    simpa only [Functor.comp_obj, StructuredArrow.toUnder_obj_hom,
      StructuredArrow.toUnder_obj_right, eqToHom_map] using
        under_hom_congr d (Functor.congr_obj hu t)
  · intro s t f
    apply (StructuredArrow.proj d F).map_injective
    simp only [Functor.map_comp, eqToHom_map]
    exact Functor.congr_hom hp f

private def structuredArrowConeLift {T : Type u} [Category.{u} T]
    (a : T ⥤ C) (b : T ⥤ Under d) (h : a ⋙ F = b ⋙ Under.forget d) :
    T ⥤ StructuredArrow d F where
  obj t := StructuredArrow.mk ((b.obj t).hom ≫ eqToHom (Functor.congr_obj h t).symm)
  map {s t} f := StructuredArrow.homMk (a.map f) (by
    change ((b.obj s).hom ≫ eqToHom _) ≫ (a ⋙ F).map f = _
    rw [Functor.congr_hom h f]
    simp [Category.assoc, Under.w_assoc])
  map_id _ := StructuredArrow.hom_ext _ _ (a.map_id _)
  map_comp _ _ := StructuredArrow.hom_ext _ _ (a.map_comp _ _)

/-- The two forgetful functors from `StructuredArrow d F` exhibit the strict
pullback of `F` along the projection from `Under d` in the ordinary category of
categories. In particular, a strictly commuting cone has a unique lift. -/
theorem isPullback_structuredArrow_toUnder :
    IsPullback (StructuredArrow.proj d F).toCatHom (StructuredArrow.toUnder d F).toCatHom
      F.toCatHom (Under.forget d).toCatHom := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rfl
  · intro T L M hp hu
    exact Cat.Hom.ext (structuredArrow_functor_ext F d
      (congrArg Cat.Hom.toFunctor hp) (congrArg Cat.Hom.toFunctor hu))
  · intro T a b h
    have w := congrArg Cat.Hom.toFunctor h
    let l := structuredArrowConeLift F d a.toFunctor b.toFunctor w
    refine ⟨l.toCatHom, rfl, Cat.Hom.ext ?_⟩
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro t
      apply StructuredArrow.obj_ext _ _ (Functor.congr_obj w t)
      change ((b.toFunctor.obj t).hom ≫ eqToHom (Functor.congr_obj w t).symm) ≫
        eqToHom (Functor.congr_obj w t) = (b.toFunctor.obj t).hom
      simp [Category.assoc]
    · intro s t f
      apply (Under.forget d).map_injective
      simp only [Functor.map_comp, eqToHom_map]
      exact Functor.congr_hom w f

end HigherToposTheory
