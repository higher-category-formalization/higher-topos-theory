module

public import HigherToposTheory.Chapter7.WielandReaderOrbit

/-!
# Inner orientations in a shuffle row

For every admissible pair of inner degrees, it suffices to evaluate the cut with both
inner bits zero. The outer orientation is still determined by the degree excess.
-/

public section

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Exchange ShuffleWeight.Sum

/-- The row evaluation premise reduces to the zero-bit case. -/
theorem OnCuts.row_input {p q N : ℕ} {m : SimplexCategory} {B : Nested complex}
    (hB : OnCuts B) (β : ⦋N⦌ ⟶ m)
    (L : (T m).X (p+q+N) →ₗ[ZMod 2] ZMod 2)
    (hl : ∀ u, L ((output (Equiv.swap 0 1) m).f (p+q+N) u) = L u)
    (hr : ∀ u, L ((output (Equiv.swap 2 3) m).f (p+q+N) u) = L u)
    (f : ℕ → ℕ → ZMod 2)
    (h0 : ∀ k s t (h : k+(s+t) = p+q), s ≤ p → t ≤ p → p ≤ s+t →
      L (fourCut k s t h ((s+t-p : ℕ) : ZMod 2) 0 0 β) = f s t) :
    ∀ k s t (h : k+(s+t) = p+q), s ≤ p → t ≤ p → p ≤ s+t →
      ∀ x y, pairLeaf β L (B (p+q) k s t h ((s+t-p : ℕ) : ZMod 2) x y) = f s t := by
  intro k s t h hs ht hp x y
  rw [hB.pair_bits k s t h _ x y β L hl hr]
  change L (((B (p+q) k s t h ((s+t-p : ℕ) : ZMod 2) 0 0) (1 : ZMod 2)).val m N (leaf β)) = _
  rw [hB]
  exact h0 k s t h hs ht hp

end HigherToposTheory.WielandTower.FourOp.Specialize
