module

public import HigherToposTheory.Chapter7.WielandVertexMixEval
import HigherToposTheory.Chapter7.WielandCylinderAdd
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Vertex evaluation detects pointed degree-zero classes

For the finite interpolation argument in HTT Warning 7.2.2.31, vertex
evaluations are additive, vanish at the basepoint and jointly detect equality.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.VertexMix

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌}

private lemma representative (a : PointH x 0) :
    ∃ (f : X ⟶ EM 0) (hf : f.app _ x = zeroVertex (ZMod 2) 0), pointRep x f hf = a := by
  obtain ⟨F, rfl⟩ := a.eq_homotopyClass
  exact ⟨F.map, (pointedMapEquiv x _ F).property, rfl⟩

/-- Every pointed class vanishes at the basepoint. -/
theorem ev_base (a : PointH x 0) : ev a x = 0 := by
  obtain ⟨f, hf, rfl⟩ := representative a
  rw [ev_rep, emEval, hf]
  rfl

/-- The zero class vanishes at every vertex. -/
theorem ev_zero (x y : X _⦋0⦌) : ev (0 : PointH x 0) y = 0 := by
  exact (ev_rep x (emZero 0) rfl y).trans (emEval_emZero 0 y)

/-- Addition of pointed classes evaluates pointwise. -/
theorem ev_add (a b : PointH x 0) (y : X _⦋0⦌) : ev (a + b) y = ev a y + ev b y := by
  obtain ⟨f, hf, rfl⟩ := representative a
  obtain ⟨g, hg, rfl⟩ := representative b
  rw [← pointRep_add x f hf g hg (emAdd_point hf hg), ev_rep, emEval_emAdd, ev_rep, ev_rep]

/-- Values at all vertices determine a pointed degree-zero class. -/
theorem ev_ext {a b : PointH x 0} (h : ∀ y, ev a y = ev b y) : a = b := by
  obtain ⟨f, hf, rfl⟩ := representative a
  obtain ⟨g, hg, rfl⟩ := representative b
  have e : f = g := emEval_ext fun y => by simpa only [ev_rep] using h y
  subst g
  rfl

end HigherToposTheory.WielandTower.VertexMix
