module

public import HigherToposTheory.Chapter7.WielandFundamentalSquare
public import HigherToposTheory.Chapter7.WielandUnaryDecomposable
import HigherToposTheory.Chapter7.WielandBalancedProduct
import HigherToposTheory.Chapter7.WielandFundamentalProduct
import HigherToposTheory.Chapter7.WielandUnbalancedProduct

/-!
# Decomposables in the first product degree

For HTT Warning 7.2.2.31, only products of two degree-`n` classes can
contribute in degree `n + n`. Two copies of the fundamental square cancel.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

private theorem classify_decomposable {n k : ℕ}
    {a : PointH (zeroVertex (ZMod 2) n) k} (ha : UnaryDecomposable n k a)
    (hk : k = n + n) :
    a = 0 ∨ cast (congrArg (PointH (zeroVertex (ZMod 2) n)) hk) a = fundamentalSquare n := by
  induction ha with
  | zero => exact Or.inl rfl
  | @add k a b _ _ ih₁ ih₂ =>
    subst k
    have ha : a = 0 ∨ a = fundamentalSquare n := ih₁ rfl
    have hb : b = 0 ∨ b = fundamentalSquare n := ih₂ rfl
    rcases ha with rfl | rfl
    · rw [zero_add]
      exact hb
    rcases hb with rfl | rfl
    · exact Or.inr (add_zero _)
    · exact Or.inl (ZModModule.add_self _)
  | @cup p q _ _ f g hf hg hc =>
    by_cases h : p < n ∨ q < n
    · exact Or.inl (unbalanced_product h f g hf hg hc)
    · have hp : p = n := by omega
      have hq : q = n := by omega
      subst p q
      exact balanced_product f g hf hg hc

/-- In the first product degree the decomposables are zero and the top square
of the fundamental class, without any distinctness assumption. -/
theorem first_decomposable {n : ℕ} (hn : 0 < n)
    (a : PointH (zeroVertex (ZMod 2) n) (n + n)) :
    UnaryDecomposable n (n + n) a ↔ a = 0 ∨ a = fundamentalSquare n := by
  constructor
  · exact fun ha => classify_decomposable ha rfl
  · rintro (rfl | rfl)
    · exact .zero _
    · exact fundamentalSquare_decomposable hn

end HigherToposTheory.WielandTower
