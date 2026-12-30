module

import HigherToposTheory.Chapter7.WielandLoopSpaceSheaf

/-! The original loop-space presheaf is a native infinity-sheaf on the
actual 2-adic quotient site, including a non-discrete circle target. -/

noncomputable section

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheory.Examples.WielandLoopSpaceSheaf

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- All actual covering monomorphisms satisfy the original local test
for the original loop-space presheaf with period-four circle target. -/
example :
    circleLoopSpacePresheaf 2 (cgForgetToTop.obj (wielandCircleCG 2 2)) ∈
      (wielandInfinitySheaves 2).obj (op ⦋0⦌) :=
  circleLoopSpacePresheaf_mem_wielandInfinitySheaves (wielandCircleCG 2 2)

/-- The actual underlying presheaf of the constructed sheaf is the
original continuous loop-space singular-complex diagram. -/
example : (circleLoopSpaceSheaf 2 (wielandCircleCG 2 2)).val =
    circleLoopSpacePresheaf 2 (cgForgetToTop.obj (wielandCircleCG 2 2)) :=
  circleLoopSpaceSheaf_val _ _

end HigherToposTheory.Examples.WielandLoopSpaceSheaf
