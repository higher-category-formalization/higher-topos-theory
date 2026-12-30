module

import HigherToposTheory.Chapter7.WielandHomotopyFixedPoints

/-! A nontrivial translation changes a homogeneous representative while
preserving the actual action-groupoid quotient simplex. -/

noncomputable section

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.WielandProfiniteSite
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.Examples.WielandHomotopyFixedPoints

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The identity homogeneous coordinate and its translation by the original
nonzero class 2 are distinct, but identify in the native homotopy quotient. -/
example :
    ∃ x y : (singularCoverEG 2 (by decide : 1 ≤ 2) ⊗
        (wielandSingularCircleFunctor 2).obj ⟨2⟩) _⦋0⦌,
      x ≠ y ∧
        (singularCoverHomogeneousQuotientMap 2 (by decide : 1 ≤ 2)).app _ x =
          (singularCoverHomogeneousQuotientMap 2 (by decide : 1 ≤ 2)).app _ y := by
  let a : singularCoverGroup 2 (by decide : 1 ≤ 2) := Multiplicative.ofAdd ⟨2, by decide⟩
  have ha : a ≠ 1 := by
    intro he
    have hz : (2 : ZMod (2 ^ 2)) = 0 := congrArg (fun b : singularCoverGroup 2
      (by decide : 1 ≤ 2) => b.toAdd.val) he
    exact (by decide : (2 : ZMod (2 ^ 2)) ≠ 0) hz
  let x : (singularCoverEG 2 (by decide : 1 ≤ 2) ⊗
      (wielandSingularCircleFunctor 2).obj ⟨2⟩) _⦋0⦌ :=
    (nerveEquiv.symm (Codiscrete.mk (1 : singularCoverGroup 2 (by decide : 1 ≤ 2))),
      TopCat.toSSetObj₀Equiv.symm (0 : wielandCircle 2 2))
  let y := (singularCoverHomogeneousAction 2 (by decide : 1 ≤ 2) a).app (op ⦋0⦌) x
  refine ⟨x, y, ?_, ?_⟩
  · intro he
    exact ha (singularCoverHomogeneousAction_free 2 (by decide : 1 ≤ 2) _ a x he.symm)
  · exact (singularCoverHomogeneousQuotientMap_eq_iff 2 (by decide : 1 ≤ 2) _ x y).2 ⟨a, rfl⟩

end HigherToposTheory.Examples.WielandHomotopyFixedPoints
