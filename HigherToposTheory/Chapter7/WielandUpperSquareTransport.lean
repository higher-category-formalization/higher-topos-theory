module

public import HigherToposTheory.Chapter7.WielandPointAction
public import HigherToposTheory.Chapter7.WielandShiftAdem

/-!
# Upper squares in the degrees of a corrected family

For HTT Warning 7.2.2.31, the upper coordinates lie one degree above
the lower ones. We express the morphism law in these successor degrees.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

variable {Y : SSet.{0}} (y : Y _⦋0⦌)

private theorem pointSq_transport (i : ℕ) {p q r s : ℕ}
    (h : p + i = q) (hp : p = r) (hq : q = s) (hr : r + i = s) (b : PointH y p) :
    cast (congrArg (PointH y) hq)
        (Eq.rec (motive := fun d _ => PointH y d) (pointSq y i p b) h) =
      cast (congrArg (PointH y) hr) (pointSq y i r (cast (congrArg (PointH y) hp) b)) := by
  subst r q s
  rfl

/-- In grades visible at the lower shift, the upper classes commute with squares
after identifying their degrees with the successors of the lower degrees. -/
theorem upper_square_transport (M : UnstableModule) (t : ℕ) (hy : (pointedSquares y).Adem)
    (A : M.Hom (shiftedModule (pointedSquares y) t hy)) (i k : ℕ) (a : M.grade k)
    (hk : t + 1 ≤ k) (n m : ℕ) (en : k - t = n + 1) (em : k + i - t = m + 1)
    (e : n + i = m) :
    cast (congrArg (PointH y) em) (A.map (k + i) (M.sq i k a) (by omega)) =
      cast (congrArg (PointH y) (show n + 1 + i = m + 1 by omega))
        (pointSq y i (n + 1) (cast (congrArg (PointH y) en) (A.map k a (by omega)))) := by
  have h : t ≤ k := by omega
  have hi : t ≤ k + i := by omega
  rw [A.comm_sq]
  refine (congrArg (cast (congrArg (PointH y) em))
    (shiftedAction_sq (pointedSquares y) t i k (A.map k a) h hi)).trans ?_
  exact pointSq_transport y i (by omega) en em (by omega) (A.map k a h)

end HigherToposTheory.WielandTower
