module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
public import HigherToposTheory.Chapter7.WielandVertexMixEval

/-!
# Detecting vertices of a generalized Eilenberg–MacLane space

For the unshifted comparison in HTT Warning 7.2.2.31, only the degree-zero
coordinates can distinguish two vertices of a product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open GEMBasis VertexMix SimplicialEilenbergMacLane

private theorem app_eq_of_ev_eq {X : SSet.{0}} (p : X _⦋0⦌) {k : ℕ} (hk : k = 0)
    (f : X ⟶ EM k) (hf : f.app _ p = zeroVertex (ZMod 2) k) (x y : X _⦋0⦌)
    (h : let a := cast (congrArg (PointH p) hk) (pointRep p f hf)
         ev a x = ev a y) : f.app _ x = f.app _ y := by
  subst k
  change ev (pointRep p f hf) x = ev (pointRep p f hf) y at h
  rw [ev_rep, ev_rep] at h
  apply Subtype.ext
  apply Subtype.ext
  funext α
  rw [Subsingleton.elim α (𝟙 _)]
  exact h

/-- Degree-zero coordinate classes separate vertices, with no finiteness assumption. -/
theorem gem_ext_zero {ι : Type} (d : ι → ℕ) {x y : (gem d) _⦋0⦌}
    (h : ∀ (i : ι) (he : d i = 0),
      let a := cast (congrArg (PointH (gemPoint d)) he) (cls d i)
      ev a x = ev a y) : x = y := by
  funext i
  by_cases he : d i = 0
  · exact app_eq_of_ev_eq (gemPoint d) he (gemProjection d i) rfl x y (h i he)
  · exact (subsingleton_cocycles_obj (A := ZMod 2) (Nat.pos_of_ne_zero he)).elim _ _

end HigherToposTheory.WielandTower.SumFiber
