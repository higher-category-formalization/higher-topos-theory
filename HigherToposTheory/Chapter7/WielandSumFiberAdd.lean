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

end HigherToposTheory.WielandTower.SumFiber
