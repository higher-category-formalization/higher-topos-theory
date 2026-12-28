module

public import HigherToposTheory.Chapter7.WielandTetraBits

/-!
# Tetrahedra in the degree-two Eilenberg–MacLane space

For the suspension calculation in HTT Warning 7.2.2.31, the four face values
determine the normalized two-cocycle on the standard tetrahedron.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

/-- Two tetrahedra with the same triangle values agree. -/
theorem tetra_ext {x y : (EM 2) _⦋3⦌} (h : tetraBits x = tetraBits y) : x = y := by
  refine Subtype.ext (Subtype.ext (funext fun α ↦ ?_))
  by_cases hα : Mono α
  · obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono (n := 2) α
    exact congrFun h i
  · exact (x.val.property α hα).trans (y.val.property α hα).symm

end HigherToposTheory.WielandTower
