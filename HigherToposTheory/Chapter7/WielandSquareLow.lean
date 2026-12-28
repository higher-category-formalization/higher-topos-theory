module

public import HigherToposTheory.Chapter7.WielandUnarySuspends
import HigherToposTheory.Chapter7.WielandUnaryBelow
import HigherToposTheory.Chapter7.WielandUnaryDiagonal

/-!
# Square words through the generator degree

For the primitive induction in HTT Warning 7.2.2.31, the low-degree
calculation needs neither cup products nor a primitivity hypothesis.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Through degree `n`, zero and the fundamental class suffice, even for `n = 0`. -/
theorem square_span_low {n k : ℕ} (h : k ≤ n) (a : PointH (zeroVertex (ZMod 2) n) k) :
    UnarySquareSpan n k a := by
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
