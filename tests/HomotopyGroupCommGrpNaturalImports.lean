module

import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural

/-!
A `module` import of `HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural` exposes the functor
`πₙ` from Eilenberg-MacLane objects to commutative group objects in degrees at least two.
-/

open CategoryTheory HigherToposTheory Opposite SSet MonoidalClosed
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``eilenbergMacLaneTargetVertex, ``sliceValueAt, ``cotensorEdgeAt, ``slicePointAt,
    ``IsInducedByComultiplication, ``SlicePullback.nonempty_fibreFunctorAt_iso,
    ``exists_natIso_eilenbergMacLane_homotopyGroup, ``exists_commGrpFunctor_homotopyGroup,
    ``IsInfinityTopos.exists_homotopyGroupFunctor_commGrp_natural]

-- The value of `eilenbergMacLaneTargetVertex` at `z : 1 ⟶ x` is `x`.
example {C : SSet.{u}} (n : ℕ) (z : (eilenbergMacLaneObjects C n : SSet.{u}) _⦋0⦌) :
    (evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C n) =
      (pointedObjectsTarget C).app (op ⦋0⦌)
        ⟨z.1, eilenbergMacLaneObjects_le_pointedObjects n _ z.2⟩ :=
  evalAtVertex_app_functionSpaceVertexEquiv _ z

-- The value at `z` of a truncation is the image under the functor of slices given by evaluation.
example {C Z : SSet.{u}} (z : Z _⦋0⦌) {g : ((ihom Z).obj C) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id g)) t) :
    (slicePointAt z b).edge = (pointSliceMap (evalAtVertex z C) g).app (op ⦋1⦌) b.edge :=
  rfl
