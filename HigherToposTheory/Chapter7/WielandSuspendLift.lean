module

public import HigherToposTheory.Chapter7.WielandSuspendExistence
public import HigherToposTheory.Chapter7.WielandSuspendAdd
public import HigherToposTheory.Chapter7.WielandSuspendSquare

/-!
# Lifting sums of square words through cohomology suspension

For HTT Warning 7.2.2.31, a sum of square words on the fundamental class
lifts by applying the same words to the fundamental class one degree higher.
This uses no suspension formula for arbitrary cup products.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {n k : ℕ} {b : PointH (zeroVertex (ZMod 2) n) k}

/-- Sums of square words belong to the closure allowing cup products. -/
theorem UnarySquareSpan.generated (h : UnarySquareSpan n k b) : UnaryGenerated n k b := by
  induction h with
  | fundamental => exact .fundamental
  | zero k => exact .zero k
  | add _ _ ha hb => exact .add ha hb
  | square i _ ha => exact .square i ha

private theorem UnarySquareSpan.cast_degree {m : ℕ} (h : UnarySquareSpan n k b) (e : k = m) :
    UnarySquareSpan n m (cast (congrArg (PointH (zeroVertex (ZMod 2) n)) e) b) := by
  subst m
  exact h

/-- Every sum of square words is the suspension of a sum of square words. -/
theorem UnarySquareSpan.lift (h : UnarySquareSpan n k b) :
    ∃ a, UnarySquareSpan (n + 1) (k + 1) a ∧ UnarySuspends a b := by
  induction h with
  | fundamental => exact ⟨_, .fundamental, unary_suspends_fundamental n⟩
  | zero k => exact ⟨0, .zero _, unary_suspends_zero n k⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, sa⟩ := ih₁
    obtain ⟨c, hc, sc⟩ := ih₂
    exact ⟨a + c, .add ha hc, sa.add sc⟩
  | @square k _ i _ ih =>
    obtain ⟨a, ha, sa⟩ := ih
    exact ⟨_, (ha.square i).cast_degree (Nat.add_right_comm k 1 i), sa.square i⟩

end HigherToposTheory.WielandTower
