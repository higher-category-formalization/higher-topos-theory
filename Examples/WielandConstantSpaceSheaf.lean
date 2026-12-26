module

import HigherToposTheory.Chapter7.WielandConstantSpaceSheaf

/-! The point satisfies every finite diagonal test, including the proper
period projections. This gives an unconditional instance of the original
constant presheaf descent theorem. -/

noncomputable section

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open HigherToposTheory HigherToposTheory.WielandProfiniteSite HigherToposTheory.FunctorAccessibility
open scoped Simplicial

namespace HigherToposTheory.Examples.WielandConstantSpaceSheaf

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev point := TopCat.of Unit

private theorem point_diagonal (B : SSet.{0}) (b : B _⦋0⦌) :
    IsIso (constantDiagramMap B (TopCat.toSSet.obj point)) := by
  refine ⟨⟨evalAtVertex b _, constantDiagramMap_eval b, ?_⟩⟩
  apply uncurry_injective
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply (TopCat.toSSetObjEquiv point d).injective
  exact Subsingleton.elim _ _

/-- Even the proper covering tests hold for the point. -/
private theorem point_diagonals : ConstantDeckDiagonals 2 point := by
  apply (constantDeckDiagonals_iff_cyclic 2 point).2
  intro d _
  let := point_diagonal _ (nerveVertex (SingleObj.star (Multiplicative (ZMod (2 ^ d)))))
  exact simplicialGeometricWeakEquivalences.of_isIso _

example : circleConstantSpacePresheaf 2 point ∈ (wielandInfinitySheaves 2).obj (op ⦋0⦌) :=
  circleConstantSpacePresheaf_mem_wielandInfinitySheaves 2 point point_diagonals

/-- The proper projection from period eight to period two has kernel of order four. -/
example : Nat.card (singularCoverGroup 2 (show 1 ≤ 3 by decide)) = 4 :=
  singularCoverGroup_card _ _

end HigherToposTheory.Examples.WielandConstantSpaceSheaf
