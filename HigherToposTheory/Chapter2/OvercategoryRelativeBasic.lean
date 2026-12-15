module

public import HigherToposTheory.Chapter2.OvercategoryChangeBasic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Elementary maps and relative overcategories

The projections, restrictions, and relative comparison are defined using the
Book's join-extension equivalence. This layer records the actual maps of HTT
Proposition 2.1.2.1 without importing their fibration properties.
-/

public section
open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial
universe u
namespace HigherToposTheory
noncomputable section

/-- The overcategory projection retains the free left factor of a join extension. -/
@[expose]
def simplicialOvercategoryProjection {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialOvercategory p ⟶ C :=
  simplicialJoinInl (simplicialOvercategory p) K ≫
    (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val

/-- Projecting any probe of the overcategory restricts its extension to the free factor. -/
theorem simplicialOvercategoryProjection_homEquiv {K C Y : SSet.{u}} (p : K ⟶ C)
    (x : Y ⟶ simplicialOvercategory p) :
    x ≫ simplicialOvercategoryProjection p =
      simplicialJoinInl Y K ≫ (simplicialOvercategoryHomEquiv p Y x).val := by
  have h := simplicialOvercategoryHomEquiv_naturality p x (𝟙 (simplicialOvercategory p))
  rw [Category.comp_id] at h
  rw [h, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  rfl

/-- Restriction of the fixed diagram under an unchanged ambient simplicial set. -/
@[expose]
def simplicialOvercategoryRestrict {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (hi : i ≫ p = r) : simplicialOvercategory p ⟶ simplicialOvercategory r :=
  simplicialOvercategoryChange p i (𝟙 C) (by simpa only [Category.comp_id] using hi)

/-- Restriction of overcategories precomposes in the fixed factor of each probe's join. -/
theorem simplicialOvercategoryHomEquiv_restrict {A B C Y : SSet.{u}}
    {p : B ⟶ C} {r : A ⟶ C} (i : A ⟶ B) (hi : i ≫ p = r)
    (z : Y ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv r Y (z ≫ simplicialOvercategoryRestrict i hi)).val =
      simplicialJoinBifunctor.map (𝟙 Y ×ₘ i) ≫ (simplicialOvercategoryHomEquiv p Y z).val := by
  rw [simplicialOvercategoryRestrict, simplicialOvercategoryHomEquiv_change, Category.comp_id]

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
