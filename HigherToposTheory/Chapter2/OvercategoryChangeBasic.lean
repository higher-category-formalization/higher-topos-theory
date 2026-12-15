module

public import HigherToposTheory.Chapter1.SimplicialOvercategories

/-!
# Maps between simplicial overcategories

Restrict the fixed diagram or change the ambient simplicial set using the Book's
join-extension equivalence from HTT Proposition 1.2.9.2. These constructions do
not use the fibration properties of the overcategory projection.
-/

public section

open CategoryTheory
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

end

end HigherToposTheory
