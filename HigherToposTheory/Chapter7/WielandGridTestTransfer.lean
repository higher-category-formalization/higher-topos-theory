module

public import HigherToposTheory.Chapter7.WielandGridTestLinear
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Spherical restriction minors in positive degrees

For the unshifted comparison test in HTT Warning 7.2.2.31, pass the
determinant identity on pointed cocycles to their cohomology classes.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridTest

open GridCycle SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- The two-by-two minors of spherical restriction vanish if they vanish on representatives. -/
theorem transfer
    (h : ∀ (s t : X _⦋n + 1⦌), Sphere x s → Sphere x t →
      ∀ (p q : X ⟶ EM (n + 1)), p.app _ x = zeroVertex (ZMod 2) (n + 1) →
        q.app _ x = zeroVertex (ZMod 2) (n + 1) →
        emEval p s * emEval q t = emEval p t * emEval q s)
    (a b : PointH x (n + 1)) (i j : Sp x n) :
    res x n a i * res x n b j = res x n a j * res x n b i := by
  obtain ⟨p, rfl⟩ := a.eq_homotopyClass
  obtain ⟨q, rfl⟩ := b.eq_homotopyClass
  have hp := (pointedMapEquiv x _ p).property
  have hq := (pointedMapEquiv x _ q).property
  simpa only [← res_rep p.map hp, ← res_rep q.map hq] using!
    h i.val j.val i.property j.property p.map q.map hp hq

end HigherToposTheory.WielandTower.GridTest
