module

import HigherToposTheory.Chapter1.HomotopyGroupoids
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-! The target loop test can be transported from one original stage to
its refinement using a single equation between local path classes. -/

open CategoryTheory SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition


universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Transfer the augmentation loop equation from the anchor to a refinement.
The local equation compares the images of the evaluated comparison followed
by the strict marked path, using the same refinement as the source path. -/
private theorem augmentationLoop_of_refinement
    {Y B C : SSet.{u}} [Y.KanComplex] [B.KanComplex] [C.KanComplex]
    (A : Y ⟶ B) (r : B ⟶ C) {p x y z : Y _⦋0⦌}
    (t : Edge p z) (q : Edge x y) (s₀ : Edge x z) (s₁ : Edge y z)
    (d₀ : HomotopyCategory.mk (A.app _ x) ⟶ HomotopyCategory.mk (A.app _ p))
    (d₁ : HomotopyCategory.mk ((A ≫ r).app _ y) ⟶ HomotopyCategory.mk ((A ≫ r).app _ p))
    (hs : homMk q ≫ homMk s₁ = homMk s₀)
    (hd : (mapHomotopyCategory (A ≫ r)).map (homMk q) ≫ d₁ =
      (mapHomotopyCategory r).map d₀)
    (h₀ : letI := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
      (mapHomotopyCategory A).map (homMk t ≫ inv (homMk s₀)) ≫ d₀ = 𝟙 _) :
    letI := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
    (mapHomotopyCategory (A ≫ r)).map (homMk t ≫ inv (homMk s₁)) ≫ d₁ = 𝟙 _ := by
  let := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  let F := mapHomotopyCategory (A ≫ r)
  have hsq : inv (homMk s₀) ≫ homMk q = inv (homMk s₁) := by
    rw [← cancel_mono (homMk s₁), Category.assoc, hs, IsIso.inv_hom_id, IsIso.inv_hom_id]
  have hcomp : F.map (homMk t ≫ inv (homMk s₀)) ≫ F.map (homMk q) =
      F.map (homMk t ≫ inv (homMk s₁)) := by
    rw [← F.map_comp, Category.assoc, hsq]
  have hmap (f : HomotopyCategory.mk p ⟶ HomotopyCategory.mk x) :
      F.map f = (mapHomotopyCategory r).map ((mapHomotopyCategory A).map f) := by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    rfl
  calc
    F.map (homMk t ≫ inv (homMk s₁)) ≫ d₁ =
        F.map (homMk t ≫ inv (homMk s₀)) ≫ F.map (homMk q) ≫ d₁ := by
      rw [← Category.assoc, hcomp]
    _ = (mapHomotopyCategory r).map ((mapHomotopyCategory A).map
        (homMk t ≫ inv (homMk s₀)) ≫ d₀) := by
      rw [hd, hmap]
      exact ((mapHomotopyCategory r).map_comp _ d₀).symm
    _ = 𝟙 _ := by
      rw [h₀]
      exact (mapHomotopyCategory r).map_id _

end

end HigherToposTheory.HoyoisEquivalenceRecognition
