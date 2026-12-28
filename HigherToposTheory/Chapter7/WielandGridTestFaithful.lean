module

public import HigherToposTheory.Chapter7.WielandGridTestLinear
import HigherToposTheory.Chapter7.WielandGridTestAll
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Detection of positive-degree pointed classes by spherical simplices

For the rank bound in the study of HTT Warning 7.2.2.31, a unique
`n`-simplex makes every `(n+1)`-simplex spherical. Thus spherical
restriction retains every value of a cocycle representative.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridTest

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- Spherical evaluations determine a pointed class if all simplices of `X`
in the preceding dimension agree. -/
theorem faithful (h : Subsingleton (X _⦋n⦌)) : Function.Injective (res x n) := by
  intro a b e
  obtain ⟨p, rfl⟩ := a.eq_homotopyClass
  obtain ⟨q, rfl⟩ := b.eq_homotopyClass
  suffices p = q by rw [this]
  apply (pointedMapEquiv x _).injective
  apply Subtype.ext
  apply emEval_ext
  intro s
  let t : Sp x n := ⟨s, all_spherical h s⟩
  exact (res_rep p.map (pointedMapEquiv x _ p).property t).symm.trans
    ((congrFun e t).trans (res_rep q.map (pointedMapEquiv x _ q).property t))

end HigherToposTheory.WielandTower.GridTest
