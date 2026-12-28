module

public import HigherToposTheory.Chapter7.WielandGlobalForm
import HigherToposTheory.Chapter7.WielandComposeBinary

/-!
# Closedness and naturality of the normalized form of a simplicial cocycle
-/

public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis SimplicialEilenbergMacLane SimplicialSteenrod

/-- The form associated to a cocycle vanishes on boundaries. -/
theorem emForm_closed {m : SimplexCategory} {n : ℕ} (x : (EM n).obj (Opposite.op m)) :
    (K.obj m).d (n+1) n ≫ emForm x = 0 := by
  have h : readLeaf (emForm x) = x.1.1 := funext (emForm_leaf x)
  apply leaf_ext
  intro β
  change readLeaf ((K.obj m).d (n+1) n ≫ emForm x) β = 0
  rw [readD, h]
  exact congrFun x.2 β

/-- Pulling back the form along a simplex map agrees with pulling back the cocycle. -/
theorem emForm_map {m l : SimplexCategory} {n : ℕ} (f : m ⟶ l)
    (x : (EM n).obj (Opposite.op l)) :
    (K.map f).f n ≫ emForm x = emForm ((EM n).map f.op x) := by
  apply leaf_ext
  intro β
  rw [ModuleCat.comp_apply, leaf_map, emForm_leaf, emForm_leaf]
  rfl

end HigherToposTheory.WielandTower.FourOp.Specialize
