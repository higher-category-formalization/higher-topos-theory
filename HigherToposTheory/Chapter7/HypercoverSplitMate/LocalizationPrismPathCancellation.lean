module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import HigherToposTheory.Chapter1.HomotopyGroupoids

/-! Compose the two prisms along their common diagonal, using naturality
of the mate-augmentation homotopy on the specified moving source path. -/

open CategoryTheory

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

noncomputable section

/-- The two diagonal side paths cancel between the two prism equations.
The forward comparison is the middle face followed by the mate and
augmentation face. -/
private theorem localizationPrism_forwardClass {C : Type*} [Category C] [IsGroupoid C]
    {c w u u' v x y : C}
    (T₀ : c ⟶ u) (T₁ : c ⟶ v) (α₀ : w ⟶ u) (α₁ : w ⟶ u')
    (W₀ : u ⟶ x) (W : u' ⟶ x) (W₁ : v ⟶ y) (qR : u' ⟶ v) (qA : x ⟶ y)
    (middle : T₀ ≫ inv α₀ ≫ α₁ = T₁ ≫ inv qR)
    (mate : α₀ ≫ W₀ = α₁ ≫ W)
    (naturality : qR ≫ W₁ = W ≫ qA) :
    (T₀ ≫ W₀) ≫ qA = T₁ ≫ W₁ := by
  have hW : W₀ = inv α₀ ≫ α₁ ≫ W := by
    rw [← cancel_epi α₀, IsIso.hom_inv_id_assoc, mate]
  calc
    (T₀ ≫ W₀) ≫ qA = (T₀ ≫ inv α₀ ≫ α₁) ≫ W ≫ qA := by
      rw [hW]
      simp only [Category.assoc]
    _ = (T₁ ≫ inv qR) ≫ qR ≫ W₁ := by rw [middle, naturality]
    _ = T₁ ≫ W₁ := by rw [Category.assoc, IsIso.inv_hom_id_assoc]

/-- Read the equation in the reverse orientation used by the raw marked
comparison homotopy and retain the strict marked path at the end. -/
private theorem localizationPrism_reverseMarkedClass {C : Type*} [Category C] [IsGroupoid C]
    {c x y p : C} (F₀ : c ⟶ x) (F₁ : c ⟶ y) (qA : x ⟶ y)
    (H₀ : x ⟶ c) (H₁ : y ⟶ c) (s : c ⟶ p)
    (forward : F₀ ≫ qA = F₁) (i₀ : H₀ ≫ F₀ = 𝟙 x) (i₁ : H₁ ≫ F₁ = 𝟙 y) :
    qA ≫ (H₁ ≫ s) = H₀ ≫ s := by
  have eq : qA ≫ H₁ = H₀ := by
    rw [← cancel_mono F₁, Category.assoc, i₁, Category.comp_id, ← forward, ← Category.assoc,
      i₀, Category.id_comp]
  rw [← Category.assoc, eq]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
