module

import HigherToposTheory.Chapter7.ProductBoundaryRestriction
import all Examples.ProductFiniteLimits
import all Examples.ProductLeftExactComparison

/-!
Moving instances of the wedge and boundary steps in the proof of **HTT Lemma 7.3.3.5**, with
`C = D = X = Δ[1]` (final object `1`).

* `categoricalEquivalences_wedgeLeftExactRestriction_deltaOne`: restriction
  `Fun(W, Δ[1])' → [Δ[1], Δ[1]] × [Δ[1], Δ[1]]` from the wedge is a categorical equivalence.
* `wedgeLeftExactRestriction_productWedgeRestriction_minVertex`: the meet functor, restricted to
  the wedge and then to the two legs, gives the same pair as the comparison functor; both
  components are the identity of `Δ[1]` (`productLeftExactRestriction_minVertex`).
* `isLeftExact_minMap_finalLeft`: through `mem_boundaryLeftExactFunctors_iff`, the restriction
  of the meet to `C₀ × D` is left exact.
* `productLeftExactRestriction_deltaOne_iff`: for these inputs, the comparison functor is an
  equivalence iff the boundary restriction `φ` is.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.ProductBoundaryRestriction

open HigherToposTheory.Examples.ProductFiniteLimits
open HigherToposTheory.Examples.ProductLeftExactComparison

noncomputable section

/-- The wedge step for `C = D = X = Δ[1]`. -/
theorem categoricalEquivalences_wedgeLeftExactRestriction_deltaOne :
    categoricalEquivalences (wedgeLeftExactRestriction v1 v1 (Δ[1] : SSet.{0})) :=
  categoricalEquivalences_wedgeLeftExactRestriction _ admitsFiniteColimits_op_deltaOne
    admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1 ⟨v1, isFinal_v1⟩

/-- The meet functor, restricted to the wedge and then to the legs, is sent to the same pair
as under the comparison functor. -/
theorem wedgeLeftExactRestriction_productWedgeRestriction_minVertex :
    (wedgeLeftExactRestriction v1 v1 (Δ[1] : SSet.{0})).app (op ⦋0⦌)
        ((productWedgeRestriction v1 v1 Δ[1] admitsFiniteColimits_op_deltaOne
          admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1).app (op ⦋0⦌) minVertex) =
      (productLeftExactRestriction admitsFiniteColimits_op_deltaOne
        admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1 Δ[1]).app (op ⦋0⦌) minVertex := by
  rw [← productWedgeRestriction_comp_wedgeLeftExactRestriction]
  rfl

/-- The restriction of the meet to the boundary lies in `Fun(K, Δ[1])'`, so its restriction to
`C₀ × D` is left exact. -/
theorem isLeftExact_minMap_finalLeft :
    IsLeftExact (finalLeftToBoundary (Δ[1] : SSet.{0}) Δ[1] ≫
      functorSimplicialSetVertexEquiv _ _
        ((productBoundaryRestriction isFinal_v1 isFinal_v1 (Δ[1] : SSet.{0})
          admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne).app (op ⦋0⦌)
            minVertex).1) :=
  ((mem_boundaryLeftExactFunctors_iff isFinal_v1 isFinal_v1 _ admitsFiniteColimits_op_deltaOne
    admitsFiniteColimits_op_deltaOne _).1
      ((productBoundaryRestriction isFinal_v1 isFinal_v1 (Δ[1] : SSet.{0})
        admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne).app (op ⦋0⦌)
          minVertex).2).1

/-- For `C = D = X = Δ[1]`, the comparison functor is an equivalence iff `φ` is. -/
theorem productLeftExactRestriction_deltaOne_iff :
    categoricalEquivalences (productLeftExactRestriction admitsFiniteColimits_op_deltaOne
        admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1 (Δ[1] : SSet.{0})) ↔
      categoricalEquivalences (productBoundaryRestriction isFinal_v1 isFinal_v1 (Δ[1] : SSet.{0})
        admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne) :=
  categoricalEquivalences_productLeftExactRestriction_iff_boundary isFinal_v1 isFinal_v1 _
    admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne ⟨v1, isFinal_v1⟩

end

end HigherToposTheory.Examples.ProductBoundaryRestriction
