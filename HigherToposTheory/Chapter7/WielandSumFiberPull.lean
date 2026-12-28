module

public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.WielandVertexMixEval
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Vertex evaluation commutes with pointed pullback

For the first fiber in the Wieland tower (HTT Warning 7.2.2.31), a coordinate
of degree zero can be evaluated before or after pulling it back.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open VertexMix

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌}

/-- Pullback evaluates a pointed class at the image vertex. -/
theorem ev_pull (f : PMap x y) (a : PointH y 0) (u : X _⦋0⦌) :
    ev (pointPullLinear f 0 a) u = ev a (f.map.app _ u) := by
  obtain ⟨g, rfl⟩ := a.eq_homotopyClass
  have hg := (pointedMapEquiv y _ g).property
  have hf := (pointedMapEquiv x y f).property
  exact (ev_rep x (f.map ≫ g.map) ((congrArg (g.map.app _) hf).trans hg) u).trans
    ((emEval_comp f.map g.map u).trans (ev_rep y g.map hg (f.map.app _ u)).symm)

/-- The same evaluation formula for a coordinate whose degree is equal to zero. -/
theorem ev_pull_cast (f : PMap x y) {k : ℕ} (h : k = 0) (a : PointH y k) (u : X _⦋0⦌) :
    ev (cast (congrArg (PointH x) h) (pointPullLinear f k a)) u =
      ev (cast (congrArg (PointH y) h) a) (f.map.app _ u) := by
  subst k
  exact ev_pull f a u

end HigherToposTheory.WielandTower.SumFiber
