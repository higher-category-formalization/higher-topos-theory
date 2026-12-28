module

public import HigherToposTheory.Chapter7.WielandFaceProfile
public import HigherToposTheory.Chapter7.WielandMatrixCochain
public import HigherToposTheory.Chapter7.WielandMatrixCycle

/-!
# Realizing the matrix of codimension-two faces

For the suspension test in HTT Warning 7.2.2.31, the deleted rows prescribe
the face profiles of a unique simplex of the mod-two Eilenberg–MacLane space.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

variable {n : ℕ} (G : Fin (n + 3) → Fin (n + 3) → ZMod 2)
    (hsym : ∀ i j, G i j = G j i) (hd : ∀ i, G i i = 0) (he : ∀ i, ∑ j, G i j = 0)

include hsym hd he

/-- A symmetric matrix with zero diagonal and even rows is realized by a simplex. -/
theorem matrix_realize :
    ∃ y : (EM n) _⦋n + 2⦌, ∀ i : Fin (n + 3),
      faceProfile ((EM n).map (SimplexCategory.δ i).op y) = deletedRow G i := by
  obtain ⟨c, hc, hv⟩ := matrix_cochain G hsym
  exact ⟨⟨⟨c, hc⟩, matrix_cycle G hd he c hc hv⟩, fun i => funext (hv i)⟩

/-- The deleted rows determine the realizing simplex uniquely. -/
theorem matrix_realize_unique :
    ∃! y : (EM n) _⦋n + 2⦌, ∀ i : Fin (n + 3),
      faceProfile ((EM n).map (SimplexCategory.δ i).op y) = deletedRow G i := by
  obtain ⟨y, hy⟩ := matrix_realize G hsym hd he
  refine ⟨y, hy, fun z hz => Subtype.ext (Subtype.ext (funext fun α => ?_))⟩
  by_cases hα : Mono α
  · obtain ⟨i, β, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective (n := n + 1) α (by
      rw [← SimplexCategory.epi_iff_surjective]
      intro h
      have := SimplexCategory.le_of_epi α
      omega)
    have := mono_of_mono β (SimplexCategory.δ i)
    obtain ⟨j, rfl⟩ := SimplexCategory.eq_δ_of_mono (n := n) β
    exact congrFun ((hz i).trans (hy i).symm) j
  · exact (z.1.2 α hα).trans (y.1.2 α hα).symm

end HigherToposTheory.WielandTower
