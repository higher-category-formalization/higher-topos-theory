module

public import HigherToposTheory.Chapter7.WielandOmittedPair

/-!
# Symmetric matrix values on codimension-two faces

For HTT Warning 7.2.2.31, the matrix cochain reads an entry indexed by
the two omitted vertices. Either order of deletion gives the same value.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

/-- The value prescribed by a symmetric matrix depends only on the composite face. -/
theorem pair_value {n : ℕ} (G : Fin (n + 3) → Fin (n + 3) → ZMod 2)
    (hsym : ∀ i j, G i j = G j i) (i k : Fin (n + 3)) (j l : Fin (n + 2))
    (h : SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.δ l ≫ SimplexCategory.δ k) :
    deletedRow G i j = deletedRow G k l := by
  have hp : ({i, i.succAbove j} : Set (Fin (n + 3))) = {k, k.succAbove l} := by
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← omitted_pair i j a, h, omitted_pair k l a]
  rcases Set.pair_eq_pair_iff.mp hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact congrArg₂ G h₁ h₂
  · exact (congrArg₂ G h₁ h₂).trans (hsym _ _)

end HigherToposTheory.WielandTower
