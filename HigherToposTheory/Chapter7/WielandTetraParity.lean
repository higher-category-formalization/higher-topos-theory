module

public import HigherToposTheory.Chapter7.WielandTetraBits

/-!
# Parity of triangle values on a tetrahedron

For the suspension test in HTT Warning 7.2.2.31, group the even face patterns
into four degenerate cases, two further cases and the alternating pair.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The cocycle equation leaves exactly eight possible words in deletion order. -/
theorem tetra_cases (x : (EM 2) _⦋3⦌) :
    tetraBits x = ![0, 0, 0, 0] ∨ tetraBits x = ![1, 1, 0, 0] ∨
    tetraBits x = ![0, 1, 1, 0] ∨ tetraBits x = ![0, 0, 1, 1] ∨
    tetraBits x = ![1, 0, 0, 1] ∨ tetraBits x = ![1, 1, 1, 1] ∨
    tetraBits x = ![1, 0, 1, 0] ∨ tetraBits x = ![0, 1, 0, 1] := by
  have h : tetraBits x 0 + tetraBits x 1 + tetraBits x 2 + tetraBits x 3 = 0 := by
    have hc : cobdry x.1.1 = 0 := x.2
    have hs := congrFun hc (𝟙 _)
    rw [cobdry_zmod2_apply, Fin.sum_univ_four, Pi.zero_apply] at hs
    simpa only [Category.comp_id, tetraBits] using hs
  generalize tetraBits x = b at h ⊢
  rw [show b = ![b 0, b 1, b 2, b 3] by funext i; fin_cases i <;> rfl]
  generalize b 0 = a₀, b 1 = a₁, b 2 = a₂, b 3 = a₃ at h ⊢
  revert h
  decide +revert

end HigherToposTheory.WielandTower
