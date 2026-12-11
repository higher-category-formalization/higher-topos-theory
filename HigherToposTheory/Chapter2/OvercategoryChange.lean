module

public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Change of diagram and ambient simplicial set in an overcategory

The induced map in HTT Proposition 1.2.9.3 (April 9, 2017, printed p. 43,
PDF p. 61) postcomposes join extensions with an ambient map. Reindexing
the diagram on the right join factor gives the restriction maps used
on the fibers in Lemma 2.4.5.1 (printed pp. 134–135, PDF pp. 152–153).

The companion treats [postcomposition](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/OvercategoryRelativeComparison.lean)
and [restriction](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/OvercategoryRestriction.lean)
in its join-extension model. Here their simultaneous change is obtained
directly from the Book's universal property.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Restrict the fixed diagram and postcompose with an ambient simplicial map. -/
def simplicialOvercategoryChange {A K C D : SSet.{u}} (p : K ⟶ C) {r : A ⟶ D}
    (i : A ⟶ K) (q : C ⟶ D) (h : i ≫ p ≫ q = r) :
    simplicialOvercategory p ⟶ simplicialOvercategory r := by
  let U := simplicialOvercategory p
  let z := simplicialOvercategoryHomEquiv p U (𝟙 U)
  refine (simplicialOvercategoryHomEquiv r U).symm
    ⟨simplicialJoinBifunctor.map (𝟙 U ×ₘ i) ≫ z.val ≫ q, ?_⟩
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr U K), z.property, h]

/-- On each simplicial probe, change of diagram and ambient simplicial set
acts on the actual join extension. -/
theorem simplicialOvercategoryHomEquiv_change {A K C D Y : SSet.{u}}
    (p : K ⟶ C) {r : A ⟶ D} (i : A ⟶ K) (q : C ⟶ D) (h : i ≫ p ≫ q = r)
    (x : Y ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv r Y (x ≫ simplicialOvercategoryChange p i q h)).val =
      simplicialJoinBifunctor.map (𝟙 Y ×ₘ i) ≫
        (simplicialOvercategoryHomEquiv p Y x).val ≫ q := by
  let U := simplicialOvercategory p
  let z := simplicialOvercategoryHomEquiv p U (𝟙 U)
  have hc : (simplicialOvercategoryHomEquiv r U (simplicialOvercategoryChange p i q h)).val =
      simplicialJoinBifunctor.map (𝟙 U ×ₘ i) ≫ z.val ≫ q := by
    unfold simplicialOvercategoryChange
    rw [Equiv.apply_symm_apply]
  have hx := simplicialOvercategoryHomEquiv_naturality p x (𝟙 U)
  rw [Category.comp_id] at hx
  rw [simplicialOvercategoryHomEquiv_naturality, hc, hx]
  simp only [U, z, ← Category.assoc, ← Functor.map_comp, prod_comp,
    Category.id_comp, Category.comp_id]

/-- Projection of an overcategory change is the ambient map on the projection. -/
theorem simplicialOvercategoryChange_projection {A K C D : SSet.{u}}
    (p : K ⟶ C) {r : A ⟶ D} (i : A ⟶ K) (q : C ⟶ D) (h : i ≫ p ≫ q = r) :
    simplicialOvercategoryChange p i q h ≫ simplicialOvercategoryProjection r =
      simplicialOvercategoryProjection p ≫ q := by
  let U := simplicialOvercategory p
  have hc := simplicialOvercategoryHomEquiv_change p i q h (𝟙 U)
  have hp := simplicialOvercategoryProjection_homEquiv p (𝟙 U)
  rw [Category.id_comp] at hc hp
  rw [simplicialOvercategoryProjection_homEquiv, hc, ← Category.assoc,
    simplicialJoinInl_naturality, Category.id_comp, hp, Category.assoc]

/-- The strict fiber of the overcategory projection at a vertex. -/
abbrev simplicialOvercategoryFiber {K C : SSet.{u}} (p : K ⟶ C) (x : Δ[0] ⟶ C) :
    SSet.{u} :=
  pullback (simplicialOvercategoryProjection p) x

/-- Change of diagram and ambient simplicial set induces a map of strict fibers
over the given vertex and its image. -/
def simplicialOvercategoryFiberChange {A K C D : SSet.{u}} (p : K ⟶ C) {r : A ⟶ D}
    (i : A ⟶ K) (q : C ⟶ D) (h : i ≫ p ≫ q = r) (x : Δ[0] ⟶ C) :
    simplicialOvercategoryFiber p x ⟶ simplicialOvercategoryFiber r (x ≫ q) :=
  pullback.lift
    (pullback.fst (simplicialOvercategoryProjection p) x ≫ simplicialOvercategoryChange p i q h)
    (pullback.snd (simplicialOvercategoryProjection p) x)
    (by
      rw [Category.assoc, simplicialOvercategoryChange_projection, ← Category.assoc,
        pullback.condition, Category.assoc])

/-- The fiber change acts on the overcategory leg by the actual change map. -/
@[reassoc (attr := simp)]
theorem simplicialOvercategoryFiberChange_fst {A K C D : SSet.{u}}
    (p : K ⟶ C) {r : A ⟶ D} (i : A ⟶ K) (q : C ⟶ D) (h : i ≫ p ≫ q = r)
    (x : Δ[0] ⟶ C) :
    simplicialOvercategoryFiberChange p i q h x ≫
        pullback.fst (simplicialOvercategoryProjection r) (x ≫ q) =
      pullback.fst (simplicialOvercategoryProjection p) x ≫ simplicialOvercategoryChange p i q h := by
  simp only [simplicialOvercategoryFiberChange, pullback.lift_fst]

/-- The fiber change fixes the point leg of the pullback. -/
@[reassoc (attr := simp)]
theorem simplicialOvercategoryFiberChange_snd {A K C D : SSet.{u}}
    (p : K ⟶ C) {r : A ⟶ D} (i : A ⟶ K) (q : C ⟶ D) (h : i ≫ p ≫ q = r)
    (x : Δ[0] ⟶ C) :
    simplicialOvercategoryFiberChange p i q h x ≫
        pullback.snd (simplicialOvercategoryProjection r) (x ≫ q) =
      pullback.snd (simplicialOvercategoryProjection p) x := by
  simp only [simplicialOvercategoryFiberChange, pullback.lift_snd]

end

end HigherToposTheory
