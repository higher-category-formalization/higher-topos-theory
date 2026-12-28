module

public import HigherToposTheory.Chapter7.WielandPermutationOutput

/-!
# The diagonal tensor at the point

Reindexing four identical inputs leaves their tensor unchanged.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation

/-- Every output permutation fixes the fourth tensor power of a degree-zero chain
on the standard point. -/
theorem fixed (g : Exchange.S) (x : (K.obj ⦋0⦌).X 0) :
    (output g ⦋0⦌).f 0 (quad (fun _ => (⟨0, x⟩ : Elem (K.obj ⦋0⦌)))).2 =
      (quad (fun _ => (⟨0, x⟩ : Elem (K.obj ⦋0⦌)))).2 :=
  (Sigma.mk.inj (spec g (fun _ => (⟨0, x⟩ : Elem (K.obj ⦋0⦌))))).2.eq

end HigherToposTheory.WielandTower.FourOp.Specialize
