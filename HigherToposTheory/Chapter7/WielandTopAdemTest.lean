module

public import HigherToposTheory.Chapter7.WielandPointAction
public import HigherToposTheory.Chapter7.WielandUniversalAdem

/-!
# The first square after the top square

For the universal tests in the approach to HTT Warning 7.2.2.31, the right
side of the relation for `(1, n)` vanishes on degree `n` by instability.
This also holds for the pointwise equality in degree zero.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

private theorem topAdemAt_iff (M : SquareAction) (n : ℕ) (v : M.grade n) :
    M.AdemAt 1 n n v ↔ M.sq 1 (n + n) (M.sq n n v) = 0 := by
  have vanish (d : ℕ) (h : n + 0 + (1 + n) = d) :
      M.composite (1 + n) 0 n d h v = 0 := by
    subst d
    exact M.unstable (by omega) _
  simp [SquareAction.AdemAt, vanish]

/-- The universal top-degree test is the vanishing of the first square
of the top square of the generator. -/
theorem topAdem_iff (n : ℕ) :
    UniversalAdem 1 n n ↔
      (ordinarySquares (EM n)).sq 1 (n + n)
        ((ordinarySquares (EM n)).sq n n (emGenerator n)) = 0 :=
  topAdemAt_iff (ordinarySquares (EM n)) n (emGenerator n)

/-- The same vanishing criterion holds on each pointed class. -/
theorem pointedTopAdem_iff {X : SSet.{0}} (x : X _⦋0⦌) (n : ℕ) (v : PointH x n) :
    (pointedSquares x).AdemAt 1 n n v ↔
      (pointedSquares x).sq 1 (n + n) ((pointedSquares x).sq n n v) = 0 :=
  topAdemAt_iff (pointedSquares x) n v

end HigherToposTheory.WielandTower
