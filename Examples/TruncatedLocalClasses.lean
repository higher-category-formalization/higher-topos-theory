module

import HigherToposTheory.Chapter6.TruncatedLocalClasses
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for `TruncatedLocalClasses` (HTT Proposition 6.4.4.7)

In the `∞`-topos `spaces.{0}`:

* the monomorphisms (`(-1)`-truncated morphisms) of `τ≤1 spaces.{0}` form a local class in the
  sense of HTT Definition 6.1.3.8, so they are stable under pullback and under small coproducts;
* the class of all morphisms of `spaces.{0}` satisfies the locality predicate
  `TruncatedMorphismDescent.IsLocalArrowClass` used by HTT Theorem 6.4.4.5, obtained from the
  root predicate through the comparison of this file.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncatedLocalClasses

open HigherToposTheory.TruncatedLocalClasses

/-- The `(-1)`-truncated morphisms of `τ≤1 spaces.{0}` are stable under pullback and under small
coproducts in `Fun(Δ¹, τ≤1 spaces.{0})`. -/
example :
    let : (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    IsPullbackStableArrowClass
        (truncatedEdges (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}) (-1)) ∧
      IsCoproductStableArrowClass.{1, 0}
        (truncatedEdges (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}) (-1)) :=
  let h := proposition_6_4_4_7_isLocalMorphismClass isInfinityTopos_spaces.{0} 1
  ⟨h.1, h.2.1⟩

/-- Every morphism of `spaces.{0}` lies in a class satisfying the locality predicate of HTT
Theorem 6.4.4.5. -/
example :
    TruncatedMorphismDescent.IsLocalArrowClass.{1, 0}
      (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) :=
  (isLocalArrowClass_iff isInfinityTopos_spaces.{0}.admitsSmallColimits _).2
    (proposition_6_4_4_7_top_isLocalMorphismClass isInfinityTopos_spaces.{0})

end HigherToposTheory.Examples.TruncatedLocalClasses
