module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
public import HigherToposTheory.Chapter7.WielandVertexMixEval
import HigherToposTheory.Chapter7.WielandCylinderAdd

/-!
# Sums of vertices in a product of Eilenberg–MacLane spaces

For the unshifted first stage in the study of HTT Warning 7.2.2.31,
we test the coordinate classes on sums of vertices.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open GEMBasis VertexMix

/-- Add vertices coordinatewise using addition of constant cocycle maps. -/
@[expose] noncomputable def vadd {ι : Type} (d : ι → ℕ) (x y : (gem d) _⦋0⦌) :
    (gem d) _⦋0⦌ :=
  fun i => (emAdd (SSet.const (x i) : gem d ⟶ EM (d i)) (SSet.const (y i))).app _ (gemPoint d)

variable {ι : Type}

private theorem eval_sum {k : ℕ} (h : k = 0) (d : ι → ℕ) (f : gem d ⟶ EM k)
    (hf : f.app _ (gemPoint d) = SimplicialEilenbergMacLane.zeroVertex (ZMod 2) k)
    (x y : (gem d) _⦋0⦌)
    (hs : f.app _ (vadd d x y) =
      (emAdd (SSet.const (f.app _ x) : gem d ⟶ EM k) (SSet.const (f.app _ y))).app _
        (gemPoint d)) :
    let a := cast (congrArg (PointH (gemPoint d)) h) (pointRep (gemPoint d) f hf)
    ev a (vadd d x y) = ev a x + ev a y := by
  subst k
  change ev (pointRep _ f hf) _ = ev (pointRep _ f hf) _ + ev (pointRep _ f hf) _
  rw [ev_rep, ev_rep, ev_rep, emEval, hs]
  have hc (u : (EM 0) _⦋0⦌) : (SSet.const u : gem d ⟶ EM 0).app _ (gemPoint d) = u := by
    change (EM 0).map (⦋0⦌.const ⦋0⦌ 0).op u = u
    rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [emAdd_app_val, hc, hc]
  rfl

/-- Each degree-zero coordinate class evaluates additively on vertices. -/
theorem coord_add (d : ι → ℕ) (i : ι) (h : d i = 0) (x y : (gem d) _⦋0⦌) :
    let a := cast (congrArg (PointH (gemPoint d)) h) (cls d i)
    ev a (vadd d x y) = ev a x + ev a y :=
  eval_sum h d (gemProjection d i) rfl x y rfl

/-- Adding the distinguished vertex to itself gives the distinguished vertex. -/
theorem vadd_zero (d : ι → ℕ) : vadd d (gemPoint d) (gemPoint d) = gemPoint d := by
  funext i
  exact emAdd_point (x := gemPoint d) (f := emZero (d i)) (g := emZero (d i)) rfl rfl

end HigherToposTheory.WielandTower.SumFiber
