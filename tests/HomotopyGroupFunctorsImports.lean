module

import HigherToposTheory.Chapter7.HomotopyGroupFunctors

/-!
A `module` import of `HigherToposTheory.Chapter7.HomotopyGroupFunctors` exposes the existence of the
homotopy group functors on pointed objects and their restriction.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``exists_basePointEdge_edge_eq, ``IsPointedHomotopyGroupFunctor.precomp,
    ``IsPointedHomotopyGroupFunctor.isTruncatedObject_zero,
    ``IsInfinityTopos.exists_isPointedHomotopyGroupFunctor,
    ``IsInfinityTopos.exists_homotopyGroupFunctor]

-- The restriction of a functor `πₙ` on `X_*` to the Eilenberg-MacLane objects of degree `n` is `Ωⁿ`.
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
    {P : (pointedObjects X : SSet.{u + 1}) ⟶ (pointedObjects X : SSet.{u + 1})}
    (hP : IsPointedHomotopyGroupFunctor n k (𝟙 _) P) :
    let j : (eilenbergMacLaneObjects X n : SSet.{u + 1}) ⟶ (pointedObjects X : SSet.{u + 1}) :=
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects n)
    AreHomotopic (j ≫ P)
      (j ≫ iteratedLoopObject X hX.connectivityAmbient.hasZeroTruncationLimits n) := by
  intro j
  have h := hP.precomp hX.connectivityAmbient.admitsFiniteColimits_op j
  rw [Category.comp_id] at h
  exact h.areHomotopic_iteratedLoopObject hX.connectivityAmbient fun z ↦
    (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1 z.2)).2.1
