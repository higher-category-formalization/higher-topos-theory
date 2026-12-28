module

public import HigherToposTheory.Chapter7.WielandEMEvaluation

/-!
# Detecting mod-two cocycles on simplices of their degree

The injective form of `emEval_ext` lets us transfer finiteness from functions
on the degree-`n` simplices to cocycle representatives, including in degree zero.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteInput

open SimplicialEilenbergMacLane

/-- Evaluation at the identity on each `n`-simplex determines a mod-two cocycle. -/
theorem eval_injective (X : SSet.{0}) (n : ℕ) :
    Function.Injective (fun (f : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) (x : X _⦋n⦌) =>
      (f.app _ x).1.1 (𝟙 ⦋n⦌)) :=
  fun _ _ h => emEval_ext (congrFun h)

end HigherToposTheory.WielandTower.FiniteInput
