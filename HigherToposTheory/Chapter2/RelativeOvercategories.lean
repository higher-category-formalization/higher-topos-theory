module

public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts

/-!
# The relative overcategory comparison

In the overcategory cospan of HTT Proposition 2.1.2.1 (April 9, 2017,
printed p. 60, PDF p. 78), the two maps into the common overcategory
apply restriction and postcomposition in either order. We construct the
induced pullback map and identify its action on arbitrary simplicial probes.

The [companion construction](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/OvercategoryRelativeComparison.lean)
uses its join-extension adjunction and a reassociation isomorphism.
The Book checks both orders directly under its hom equivalence.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Postcomposition on overcategories with the diagram shape fixed. -/
abbrev simplicialOvercategoryPostcomp {B X S : SSet.{u}} (p : B ⟶ X) (q : X ⟶ S) :
    simplicialOvercategory p ⟶ simplicialOvercategory (p ≫ q) :=
  simplicialOvercategoryChange p (𝟙 B) q (Category.id_comp _)

/-- Postcomposition on overcategories acts by postcomposition of the actual join extension. -/
theorem simplicialOvercategoryHomEquiv_postcomp {B X S Y : SSet.{u}}
    (p : B ⟶ X) (q : X ⟶ S) (z : Y ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv (p ≫ q) Y (z ≫ simplicialOvercategoryPostcomp p q)).val =
      (simplicialOvercategoryHomEquiv p Y z).val ≫ q := by
  rw [simplicialOvercategoryPostcomp, simplicialOvercategoryHomEquiv_change,
    ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The pullback in the overcategory assertion of HTT Proposition 2.1.2.1. -/
abbrev relativeSimplicialOvercategory {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) : SSet.{u} :=
  pullback
    (simplicialOvercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 A) q (by
      rw [Category.id_comp, Category.assoc]))
    (simplicialOvercategoryRestrict (p := p ≫ q) (r := k ≫ p ≫ q) k rfl)

/-- The comparison induced by restricting the diagram and changing the ambient simplicial set. -/
def simplicialOvercategoryRelativeComparison {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    simplicialOvercategory p ⟶ relativeSimplicialOvercategory k p q := by
  refine pullback.lift (simplicialOvercategoryRestrict (p := p) (r := k ≫ p) k rfl)
    (simplicialOvercategoryPostcomp p q) ?_
  let U := simplicialOvercategory p
  apply (simplicialOvercategoryHomEquiv (k ≫ p ≫ q) U).injective
  apply Subtype.ext
  have hRestrict := simplicialOvercategoryHomEquiv_restrict (p := p) (r := k ≫ p) k rfl (𝟙 U)
  have hPostcomp := simplicialOvercategoryHomEquiv_postcomp p q (𝟙 U)
  rw [Category.id_comp] at hRestrict hPostcomp
  rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict,
    hRestrict, hPostcomp, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]

/-- The first pullback leg restricts the diagram. -/
@[reassoc (attr := simp)]
theorem simplicialOvercategoryRelativeComparison_fst {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    simplicialOvercategoryRelativeComparison k p q ≫ pullback.fst _ _ =
      simplicialOvercategoryRestrict (p := p) (r := k ≫ p) k rfl := by
  simp only [simplicialOvercategoryRelativeComparison, pullback.lift_fst]

/-- The second pullback leg postcomposes with the ambient map. -/
@[reassoc (attr := simp)]
theorem simplicialOvercategoryRelativeComparison_snd {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    simplicialOvercategoryRelativeComparison k p q ≫ pullback.snd _ _ =
      simplicialOvercategoryPostcomp p q := by
  simp only [simplicialOvercategoryRelativeComparison, pullback.lift_snd]

/-- Viewed as join extensions on any probe, the two legs restrict the right
factor and postcompose the ambient map respectively. -/
theorem simplicialOvercategoryRelativeComparison_homEquiv {A B X S Y : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (z : Y ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv (k ≫ p) Y
      (z ≫ simplicialOvercategoryRelativeComparison k p q ≫ pullback.fst _ _)).val =
        simplicialJoinBifunctor.map (𝟙 Y ×ₘ k) ≫ (simplicialOvercategoryHomEquiv p Y z).val ∧
    (simplicialOvercategoryHomEquiv (p ≫ q) Y
      (z ≫ simplicialOvercategoryRelativeComparison k p q ≫ pullback.snd _ _)).val =
        (simplicialOvercategoryHomEquiv p Y z).val ≫ q := by
  constructor
  · rw [simplicialOvercategoryRelativeComparison_fst, simplicialOvercategoryHomEquiv_restrict]
  · rw [simplicialOvercategoryRelativeComparison_snd, simplicialOvercategoryHomEquiv_postcomp]

end

end HigherToposTheory
