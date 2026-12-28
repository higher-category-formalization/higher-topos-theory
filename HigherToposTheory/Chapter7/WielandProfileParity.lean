module

public import HigherToposTheory.Chapter7.WielandFaceProfile

/-!
# Parity of face profiles

For the unary suspension test in HTT Warning 7.2.2.31, the cocycle equation
gives the parity constraint of the tetrahedron calculation in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {n : ℕ}

/-- The values of a mod-two cocycle on the facets sum to zero. -/
theorem faceProfile_even (x : (EM n) _⦋n+1⦌) : ∑ i, faceProfile x i = 0 := by
  have hc : cobdry x.1.1 = 0 := x.2
  have hs := congrFun hc (𝟙 _)
  simpa only [cobdry_zmod2_apply, Category.comp_id, Pi.zero_apply, faceProfile] using hs

/-- An odd profile cannot come from a simplex, so its extended evaluation vanishes. -/
theorem profileEval_odd (f : EM n ⟶ EM (n+1)) (v : Fin (n+2) → ZMod 2)
    (h : ∑ i, v i ≠ 0) : profileEval f v = 0 := by
  unfold profileEval
  refine dite_eq_right ?_
  rintro ⟨x, rfl⟩
  exact h (faceProfile_even x)

end HigherToposTheory.WielandTower
