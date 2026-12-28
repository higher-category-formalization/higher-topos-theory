module

public import HigherToposTheory.Chapter7.WielandTwoRankLinear
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Detection of pointed degree-two classes by spherical simplices

For the rank bound in the study of HTT Warning 7.2.2.31, a unique edge
makes every two-simplex spherical. Restriction then retains every value
needed to recover a cocycle representative.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoRank

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- If all edges coincide, spherical evaluations determine a pointed class. -/
theorem faithful (h : Subsingleton (X _⦋1⦌)) : Function.Injective (res x) := by
  intro a b e
  obtain ⟨p, rfl⟩ := a.eq_homotopyClass
  obtain ⟨q, rfl⟩ := b.eq_homotopyClass
  suffices p = q by rw [this]
  apply (pointedMapEquiv x _).injective
  apply Subtype.ext
  apply emEval_ext
  intro s
  let t : Sp x := ⟨s, fun _ => h.elim _ _⟩
  exact (res_rep p.map (pointedMapEquiv x _ p).property t).symm.trans
    ((congrFun e t).trans (res_rep q.map (pointedMapEquiv x _ q).property t))

end HigherToposTheory.WielandTower.TwoRank
