module

public import HigherToposTheory.Chapter7.WielandTwoRankLinear
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# The determinant identity on spherical restrictions

For the degree-two obstruction in HTT Warning 7.2.2.31, pass the identity
on pointed cocycles to the restriction of their cohomology classes.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoRank

open SimplicialEilenbergMacLane SquareProbe

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Every two-by-two minor of the restriction vanishes if it vanishes on representatives. -/
theorem transfer
    (h : ∀ (s t : X _⦋2⦌), Spherical x s → Spherical x t →
      ∀ (p q : X ⟶ EM 2), p.app _ x = zeroVertex (ZMod 2) 2 →
        q.app _ x = zeroVertex (ZMod 2) 2 →
        emEval p s * emEval q t = emEval p t * emEval q s)
    (a b : PointH x 2) (i j : Sp x) :
    res x a i * res x b j = res x a j * res x b i := by
  have eval (c : PointH x 2) (k : Sp x) : res x c k = emEval c.out.map k.val := by
    exact (congrArg (fun d => res x d k) c.out_eq.symm).trans
      (res_rep c.out.map (pointedMapEquiv x _ c.out).property k)
  rw [eval, eval, eval, eval]
  exact h i.val j.val i.property j.property a.out.map b.out.map
    (pointedMapEquiv x _ a.out).property (pointedMapEquiv x _ b.out).property

end HigherToposTheory.WielandTower.TwoRank
