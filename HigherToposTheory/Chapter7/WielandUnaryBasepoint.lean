module

public import HigherToposTheory.Chapter7.WielandEMEvaluation
public import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Evaluation of pointed unary operations at the zero simplex

A pointed map preserves every simplex pulled back from the zero vertex.
This also gives vanishing in degree zero, where normalization alone does not.
-/

public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A pointed unary operation evaluates to zero on the constant basepoint simplex. -/
theorem unary_eval_base {n k : ℕ}
    (f : PMap (zeroVertex (ZMod 2) n) (zeroVertex (ZMod 2) k))
    (x : (EM n) _⦋k⦌) :
    emEval f.map ((emZero n : EM n ⟶ EM n).app _ x) = 0 := by
  have hf : f.map.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) k :=
    (pointedMapEquiv _ _ f).property
  rw [← emEval_comp, emZero, SSet.const_comp, hf]
  exact emEval_emZero k x

end HigherToposTheory.WielandTower
