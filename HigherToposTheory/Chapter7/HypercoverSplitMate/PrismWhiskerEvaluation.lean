module

import HigherToposTheory.Chapter3.CartesianExponentials

/-! In the Cartesian Kan enrichment, evaluating composition at a
point carries the two whiskerings to pre- and postcomposition. -/

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition


universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem evaluation_compFamilies {T X Y Z : SSet.{u}} (p : X _⦋0⦌)
    (f : T ⟶ (ihom X).obj Y) (g : T ⟶ (ihom Y).obj Z) :
    lift f g ≫ MonoidalClosed.comp X Y Z ≫ evalAtVertex p Z =
      lift (f ≫ evalAtVertex p Y) (𝟙 T) ≫ uncurry g := by
  have h₀ : lift (SSet.const p) (𝟙 T) ≫ (X ◁ lift f g) ≫
        (α_ X ((ihom X).obj Y) ((ihom Y).obj Z)).inv =
      lift (lift (SSet.const p) f) g := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  have h₁ : lift (SSet.const p) f ≫ (ihom.ev X).app Y = f ≫ evalAtVertex p Y := by
    rw [comp_evalAtVertex, uncurry_eq, ← Category.assoc, lift_whiskerLeft]
    simp
  rw [← Category.assoc, comp_evalAtVertex, uncurry_natural_left, MonoidalClosed.comp_eq,
    uncurry_curry, compTranspose_eq]
  simp only [reassoc_of% h₀, lift_whiskerRight_assoc, h₁, uncurry_eq]
  rw [← Category.assoc (lift _ (𝟙 T)), lift_whiskerLeft]
  simp

/-- After evaluating at the original point, post-whiskering by a fixed
simplicial map postcomposes the entire family of paths. -/
private theorem evaluation_compFamily_post {T X Y Z : SSet.{u}} (p : X _⦋0⦌)
    (f : T ⟶ (ihom X).obj Y) (g : Y ⟶ Z) :
    lift f (curry (fst Y T ≫ g)) ≫ MonoidalClosed.comp X Y Z ≫ evalAtVertex p Z =
      f ≫ evalAtVertex p Y ≫ g := by
  rw [evaluation_compFamilies, uncurry_curry, lift_fst_assoc, Category.assoc]

/-- Evaluating a pre-whiskered family is evaluation at the literal image
of the point by the fixed simplicial map. -/
private theorem evaluation_compFamily_pre {T X Y Z : SSet.{u}} (p : X _⦋0⦌)
    (f : X ⟶ Y) (g : T ⟶ (ihom Y).obj Z) :
    lift (curry (fst X T ≫ f)) g ≫ MonoidalClosed.comp X Y Z ≫ evalAtVertex p Z =
      g ≫ evalAtVertex (f.app (op ⦋0⦌) p) Z := by
  rw [evaluation_compFamilies, comp_evalAtVertex p, uncurry_curry, lift_fst_assoc,
    SSet.const_comp, comp_evalAtVertex]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
