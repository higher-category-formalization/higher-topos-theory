module

public import HigherToposTheory.Chapter7.WielandUnaryGenerated
import HigherToposTheory.Chapter7.WielandUnaryBelow
import HigherToposTheory.Chapter7.WielandUnaryDiagonal

/-!
# Unary generation through the generator degree

For HTT Warning 7.2.2.31, supply the low degrees in the induction on unary
operations. The diagonal case includes the discrete space K(ℤ/2, 0).
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Through degree `n`, zero and the fundamental class suffice for generation. -/
theorem unary_low (n k : ℕ) (h : k ≤ n) (a : PointH (zeroVertex (ZMod 2) n) k) :
    UnaryGenerated n k a := by
  rcases h.lt_or_eq with hlt | rfl
  · rw [(unary_below hlt).elim a 0]
    exact .zero _
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  rcases unary_diagonal f with hz | hi
  · have e : f = RelativeMorphism.ofSimplex₀ (emZero k) _ _ rfl := RelativeMorphism.ext hz
    rw [e]
    exact .zero _
  · have e : f = RelativeMorphism.ofSimplex₀ (𝟙 (EM k)) _ _ rfl := RelativeMorphism.ext hi
    rw [e]
    exact .fundamental

end HigherToposTheory.WielandTower
