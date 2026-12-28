module

import HigherToposTheory.Chapter1.HomotopyGroupoids

/-! Paste the three endpoint squares of the actual triangle prism, with
their orientations as in coherentNerveTrianglePrism_tetrahedron_commutes. -/

open CategoryTheory

namespace HigherToposTheory.HoyoisEquivalenceRecognition


noncomputable section

/-- The internal diagonal paths cancel when the three tetrahedral squares
are pasted. The remaining equation compares the transported lower face and
the upper face with their specified side paths. -/
private theorem refinementPrism_paste {C : Type*} [Category C] [IsGroupoid C]
    {d l r b₀ b₁ m n p : C}
    (left : d ⟶ l) (right : d ⟶ r)
    (front₀ : l ⟶ m) (front₁ : l ⟶ n)
    (back₀ : r ⟶ n) (back₁ : r ⟶ p)
    (bottom₀ : d ⟶ b₀) (bottom : b₀ ⟶ m)
    (top₀ : d ⟶ b₁) (top : b₁ ⟶ p)
    (h₂ : left ≫ front₀ = bottom₀ ≫ bottom)
    (h₁ : left ≫ front₁ = right ≫ back₀)
    (h₀ : top₀ ≫ top = right ≫ back₁) :
    (bottom₀ ≫ bottom) ≫ inv front₀ ≫ front₁ =
      (top₀ ≫ top) ≫ inv back₁ ≫ back₀ := by
  rw [← h₂, h₀, Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, IsIso.hom_inv_id_assoc]
  exact h₁

end

end HigherToposTheory.HoyoisEquivalenceRecognition
