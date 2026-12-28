module

public import HigherToposTheory.Chapter7.WielandUnaryDecomposable
import HigherToposTheory.Chapter7.WielandLoopCupZero
import HigherToposTheory.Chapter7.WielandSuspendCupKernel

/-!
# Suspension kills decomposable unary operations

For HTT Warning 7.2.2.31, the relative contraction of a cup product
extends by linearity to every decomposable class.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

-- Include degree zero so that induction can vary the degree of the class.
private def KilledBySuspension (n : ℕ) :
    ∀ j, PointH (zeroVertex (ZMod 2) (n+1)) j → Prop
  | 0, _ => True
  | k+1, a => unarySuspension n k a = 0

/-- Cohomology suspension vanishes on sums of positive-degree products. -/
theorem UnaryDecomposable.suspension_zero {n k : ℕ}
    {a : PointH (zeroVertex (ZMod 2) (n+1)) (k+1)}
    (h : UnaryDecomposable (n+1) (k+1) a) : unarySuspension n k a = 0 := by
  suffices ∀ j a, UnaryDecomposable (n+1) j a → KilledBySuspension n j a from
    this _ _ h
  intro j a ha
  induction ha with
  | zero j =>
    cases j with
    | zero => trivial
    | succ k => exact map_zero (unarySuspension n k)
  | @add j a b _ _ iha ihb =>
    cases j with
    | zero => trivial
    | succ k =>
      simp only [KilledBySuspension] at iha ihb ⊢
      rw [map_add, iha, ihb, add_zero]
  | @cup p q _ hq f g hf hg hc =>
    cases q with
    | zero => exact (Nat.lt_irrefl _ hq).elim
    | succ q =>
      have hnull := loop_cup_zero (n := n) (p := p) (q := q + 1) f g hf hg
      have hzero := unarySuspension_of_null (n := n) (k := p + q)
        (cupKCocycles (p := p) (q := q + 1) f g) hc hnull
      exact hzero

end HigherToposTheory.WielandTower
