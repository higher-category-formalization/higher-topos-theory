module

public import HigherToposTheory.Chapter7.WielandTwoRankRank
import HigherToposTheory.Chapter7.WielandTwoRankSpan
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rank from vanishing minors

For the cycle test in HTT Warning 7.2.2.31, evaluating on all linear
functionals detects every class, even in an infinite-dimensional space.
-/

namespace HigherToposTheory.WielandTower.CycleTest

/-- Vanishing of all two-by-two evaluation minors bounds the rank by one. -/
public theorem rank_of_minors {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (h : ∀ (a b : V) (L M : V →ₗ[ZMod 2] ZMod 2), L a * M b = M a * L b) :
    Module.rank (ZMod 2) V ≤ 1 := by
  let ev : V →ₗ[ZMod 2] ((V →ₗ[ZMod 2] ZMod 2) → ZMod 2) := LinearMap.pi id
  refine TwoRank.rank_source ev (TwoRank.one_generator ev h) ?_
  intro a b hab
  by_contra hne
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (sub_ne_zero.mpr hne)
  have heq : L a = L b := congrFun hab L
  rw [map_sub, heq, sub_self] at hL
  exact zero_ne_one hL

end HigherToposTheory.WielandTower.CycleTest
