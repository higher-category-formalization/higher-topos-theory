module

public import HigherToposTheory.Chapter2.RelativeOvercategories
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
/-!
# Fixed-shape overcategories preserve limits of targets

For fixed `K`, the simplicial set of cones over a diagram `K ⟶ S` in HTT
Proposition 1.2.9.2 is the restricted Yoneda presheaf of that object of
`Under K`. This gives preservation of ordinary target limits, not a claim
about homotopy pullbacks or preservation of limits by a change of shape.
-/

public section

open CategoryTheory Limits Opposite
universe u v w
namespace HigherToposTheory
noncomputable section
/-- The Book cone presheaf, functorial in the ambient target under the fixed diagram shape. -/
@[expose] def overcategoryInTarget (K : SSet.{u}) : Under K ⥤ SSet.{u} :=
  CategoryTheory.yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
    (SSet.stdSimplex.{u} ⋙ simplicialJoinUnderRight K).op

/-- On a specified diagram this is the original Book overcategory, definitionally. -/
theorem overcategoryInTarget_obj {K S : SSet.{u}} (p : K ⟶ S) :
    (overcategoryInTarget K).obj (Under.mk p) = simplicialOvercategory p := rfl

/-- Evaluation at a simplex is representable on the category under the fixed shape. -/
instance (K : SSet.{u}) : PreservesLimitsOfSize.{v,w} (overcategoryInTarget K) := by
  apply preservesLimits_of_evaluation
  intro n
  change PreservesLimitsOfSize (coyoneda.obj (op ((simplicialJoinUnderRight K).obj (SSet.stdSimplex.obj n.unop))))
  infer_instance

/-- A pullback of target diagrams gives a pullback of their simplicial sets of cones. -/
theorem overcategoryInTarget_isPullback {K : SSet.{u}} {A B C D : Under K}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {i : C ⟶ D}
    (sq : IsPullback f g h i) :
    IsPullback ((overcategoryInTarget K).map f) ((overcategoryInTarget K).map g)
      ((overcategoryInTarget K).map h) ((overcategoryInTarget K).map i) :=
  (overcategoryInTarget K).map_isPullback sq

/-- In every degree, the map simply postcomposes the actual join extension. -/
theorem overcategoryInTarget_map_simplex {K : SSet.{u}} {p q : Under K} (f : p ⟶ q)
    (n : SimplexCategory) (x : (simplicialOvercategory p.hom).obj (op n)) :
    (simplicialOvercategorySimplexEquiv q.hom n
      (((overcategoryInTarget K).map f).app (op n) x)).val =
    (simplicialOvercategorySimplexEquiv p.hom n x).val ≫ f.right := rfl

/-- It suffices that the four underlying simplicial sets form a pullback. -/
theorem overcategoryInTarget_isPullback_of_forget {K : SSet.{u}} {A B C D : Under K}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {i : C ⟶ D}
    (sq : IsPullback f.right g.right h.right i.right) :
    IsPullback ((overcategoryInTarget K).map f) ((overcategoryInTarget K).map g)
      ((overcategoryInTarget K).map h) ((overcategoryInTarget K).map i) :=
  overcategoryInTarget_isPullback (IsPullback.of_map_of_faithful (Under.forget K) sq)

/-- The target action agrees with the existing map used in the relative overcategory comparison. -/
theorem overcategoryInTarget_map_postcomp {K C D : SSet.{u}}
    (p : K ⟶ C) (q : C ⟶ D) :
    (overcategoryInTarget K).map (Under.homMk q (show p ≫ q = p ≫ q from rfl)) =
      simplicialOvercategoryPostcomp p q := by
  apply NatTrans.ext
  funext n
  ext x
  let z : SSet.stdSimplex.obj n.unop ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm x
  have e := simplicialOvercategoryHomEquiv_postcomp p q z
  rw [simplicialOvercategoryHomEquiv_stdSimplex, simplicialOvercategoryHomEquiv_stdSimplex] at e
  change (simplicialOvercategorySimplexEquiv (p ≫ q) n.unop (SSet.yonedaEquiv (z ≫ _))).val =
    (simplicialOvercategorySimplexEquiv p n.unop (SSet.yonedaEquiv z)).val ≫ q at e
  rw [SSet.yonedaEquiv_comp] at e
  have ez : SSet.yonedaEquiv z = x := Equiv.apply_symm_apply _ _
  rw [ez] at e
  apply (simplicialOvercategorySimplexEquiv (p ≫ q) n.unop).injective
  exact Subtype.ext (e.symm)
end
end HigherToposTheory
