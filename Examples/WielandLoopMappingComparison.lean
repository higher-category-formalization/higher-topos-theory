module

import HigherToposTheory.Chapter7.WielandLoopMappingComparison
import HigherToposTheory.Chapter3.CartesianExponentials

/-! Evaluation of the internal mapping-space comparison recovers each original
constant loop, including the nontrivial class 2 in the period-four circle. -/

noncomputable section

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheory.Examples.WielandLoopMappingComparison

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- At level 1, the actual singular comparison into maps valued in the
period-four circle recovers the original target singular simplex upon
evaluating a constant map at the source orbit's origin. -/
example :
    let K := wielandCircleCG 2 2
    let X : (WielandObj 2)ᵒᵖ := op ⟨1⟩
    let z : (wielandSingularCircleFunctor 2).obj ⟨1⟩ _⦋0⦌ :=
      TopCat.toSSetObj₀Equiv.symm (0 : wielandCircle 2 1)
    let k : TopCat.toSSet.obj (cgForgetToTop.obj K) _⦋0⦌ :=
      TopCat.toSSetObj₀Equiv.symm ((2 : ℝ) : wielandCircle 2 2)
    (evalAtVertex z (TopCat.toSSet.obj (cgForgetToTop.obj K))).app (op ⦋0⦌)
      ((circleLoopMappingComparison 2 K).app X |>.app (op ⦋0⦌)
        ((circleLoopConstantSingular 2 (cgForgetToTop.obj K)).app X |>.app (op ⦋0⦌) k)) = k := by
  dsimp only
  let K := wielandCircleCG 2 2
  let X : (WielandObj 2)ᵒᵖ := op ⟨1⟩
  let z : (wielandSingularCircleFunctor 2).obj ⟨1⟩ _⦋0⦌ :=
    TopCat.toSSetObj₀Equiv.symm (0 : wielandCircle 2 1)
  let k : TopCat.toSSet.obj (cgForgetToTop.obj K) _⦋0⦌ :=
    TopCat.toSSetObj₀Equiv.symm ((2 : ℝ) : wielandCircle 2 2)
  have h : (circleLoopConstantSingular 2 (cgForgetToTop.obj K)).app X ≫
      (circleLoopMappingComparison 2 K).app X ≫ evalAtVertex z _ = 𝟙 _ := by
    let E := wielandCircleCG 2 1
    let z' : TopCat.toSSet.obj (cgForgetToTop.obj E) _⦋0⦌ := z
    change TopCat.toSSet.map (compactOpenConstant E K) ≫ singularCompactOpenComparison E K ≫
      evalAtVertex z' (TopCat.toSSet.obj (cgForgetToTop.obj K)) = 𝟙 _
    rw [← Category.assoc, singularCompactOpenComparison_constant, comp_evalAtVertex, uncurry_curry]
    exact CartesianMonoidalCategory.lift_snd _ _
  exact congrArg (fun f : TopCat.toSSet.obj (cgForgetToTop.obj K) ⟶ _ => f.app (op ⦋0⦌) k) h

end HigherToposTheory.Examples.WielandLoopMappingComparison
