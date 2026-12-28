module

public import HigherToposTheory.Chapter7.WielandAdemAt
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.BigOperators.Pi

/-!
# Products of square actions

For the Sullivan argument in HTT Warning 7.2.2.31, we evaluate the same
squares on a class and a test vector. Each Adem relation can be checked
separately, even when the first action only satisfies smaller-index relations.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- The degreewise product with componentwise squares. -/
@[expose] public noncomputable def pairAction (M N : SquareAction) : SquareAction where
  grade n := M.grade n × N.grade n
  sq i n := (M.sq i n).prodMap (N.sq i n)
  sq_zero n x := Prod.ext (M.sq_zero n x.1) (N.sq_zero n x.2)
  unstable h x := Prod.ext (M.unstable h x.1) (N.unstable h x.2)

public theorem pair_composite (M N : SquareAction) (a b n d : ℕ) (h : n + b + a = d)
    (x : M.grade n) (y : N.grade n) :
    (pairAction M N).composite a b n d h (x, y) =
      (M.composite a b n d h x, N.composite a b n d h y) := by
  subst d
  rfl

public theorem pair_adem_iff (M N : SquareAction) (a b n : ℕ) (x : M.grade n) (y : N.grade n) :
    (pairAction M N).AdemAt a b n (x, y) ↔ M.AdemAt a b n x ∧ N.AdemAt a b n y := by
  unfold SquareAction.AdemAt
  simp only [pair_composite]
  erw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rfl

end HigherToposTheory.WielandTower
