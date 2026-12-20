module

import HigherToposTheory.Chapter1.ReedySimplexCategory

/-! The first coface and codegeneracy lie in different Reedy classes. -/

namespace HigherToposTheory.Examples

open CategoryTheory SimplexCategory
open scoped Simplicial

private abbrev face : ⦋0⦌ ⟶ ⦋1⦌ := δ 0
private abbrev degeneracy : ⦋1⦌ ⟶ ⦋0⦌ := σ 0

example : simplexReedyCategory.right face ∧ ¬ simplexReedyCategory.left face := by
  refine ⟨?_, ?_⟩
  · change Mono face
    infer_instance
  · intro h
    let : Epi face := h
    exact Nat.not_succ_le_zero 0 (le_of_epi face)

example : simplexReedyCategory.left degeneracy ∧ ¬ simplexReedyCategory.right degeneracy := by
  refine ⟨?_, ?_⟩
  · change Epi degeneracy
    infer_instance
  · intro h
    let : Mono degeneracy := h
    exact Nat.not_succ_le_zero 0 (le_of_mono degeneracy)

example : ∃! d : ⦋0⦌ ⟶ ⦋0⦌, degeneracy ≫ d = degeneracy ∧ d ≫ face = face := by
  have left : simplexReedyCategory.left degeneracy := show Epi degeneracy by infer_instance
  have right : simplexReedyCategory.right face := show Mono face by infer_instance
  exact hasUniqueLiftingProperty_iff.mp
    ((simplexReedyCategory.factorizationSystem.left_iff degeneracy).mp left face right) ⟨rfl⟩

end HigherToposTheory.Examples
