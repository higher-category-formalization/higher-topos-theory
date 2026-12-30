module

import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Index

/-! A degree-raising face in the literal indexing square of HTT 6.5.3.9. -/

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial
open HigherToposTheory.CoskeletalHypercoverEffectivity

set_option backward.isDefEq.respectTransparency false

private abbrev VertexBound := (show ObjectProperty SemiSimplexCategory from fun x ↦
  x.len ≤ 1).FullSubcategory

private def source : VertexBound := ⟨⦋0⦌ₛ, by decide⟩
private def target : VertexBound := ⟨⦋1⦌ₛ, by decide⟩

private def face : source ⟶ target :=
  ObjectProperty.homMk
    (SemiSimplexCategory.homOfMono (n := ⦋0⦌ₛ) (m := ⦋1⦌ₛ) (SimplexCategory.δ (0 : Fin 2)))

private theorem face_map : (truncatedSimplex 1).map face = SimplexCategory.δ (0 : Fin 2) :=
  SemiSimplexCategory.toSimplexCategory_map_homOfMono _

-- This is the face sending the sole vertex to 1.
example : ((truncatedSimplex 1).map face).toOrderHom 0 = (1 : Fin 2) := by
  rw [face_map]
  change (SimplexCategory.δ (0 : Fin 2)) (0 : Fin 1) = (1 : Fin 2)
  rw [SimplexCategory.δ_apply]
  rfl

example : (boundaryDiagonal 1).map face ≍
    ((WithInitial.homTo ⦋1⦌, SimplexCategory.δ (0 : Fin 2)) :
      ((WithInitial.star, ⦋0⦌) : CechIndex) ⟶ (.of ⦋1⦌, ⦋1⦌)) := by
  have h := boundaryDiagonal_map_crossing (by decide) rfl face
  rw [face_map] at h
  exact h

example : (boundaryZeroRow 1).map face ≍
    ((WithInitial.homTo ⦋0⦌, SimplexCategory.δ (0 : Fin 2)) :
      ((WithInitial.star, ⦋0⦌) : CechIndex) ⟶ (.of ⦋0⦌, ⦋1⦌)) := by
  have h := boundaryZeroRow_map_crossing (by decide) rfl face
  rw [face_map] at h
  exact h
