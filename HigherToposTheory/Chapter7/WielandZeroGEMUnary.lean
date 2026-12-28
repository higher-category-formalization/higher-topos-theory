module

public import HigherToposTheory.Chapter7.WielandUnaryGenerated
import HigherToposTheory.Chapter7.WielandSingleInputZero

/-!
# Unary generation on the discrete mod-two coordinate

For HTT Warning 7.2.2.31, the unary test for a degree-zero factor needs
only the zero and fundamental classes. In degree zero, the single-input
dichotomy uses evaluation on the two vertices to determine a pointed map.
-/

public section

namespace HigherToposTheory.WielandTower.ZeroGEM

open SimplicialEilenbergMacLane

/-- Every pointed class on the discrete coordinate is generated in every degree. -/
theorem unary_zero (k : ℕ) (a : PointH (zeroVertex (ZMod 2) 0) k) :
    UnaryGenerated 0 k a := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases SingleInput.dichotomy 0 a with rfl | rfl
    · exact .zero 0
    · exact .fundamental
  · rw [(SingleInput.zero_high k hk).elim a 0]
    exact .zero k

end HigherToposTheory.WielandTower.ZeroGEM
