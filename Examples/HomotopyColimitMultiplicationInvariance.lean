module

import HigherToposTheory.Chapter1.HomotopyColimitMultiplicationCounterexample
import HigherToposTheory.Chapter1.HomotopyColimitMultiplicationInvariance
import HigherToposTheory.Chapter1.HomotopyLeftKanReplacement

/-!
Condition (∗) of HTT Definition A.3.6.5 and its homotopy invariant form are different.

In the model structure on the Boolean algebra `{⊥, e, y, ⊤}` in which `e ≤ ⊤` is the only
nonidentity weak equivalence, homotopy products with every fibrant object preserve homotopy
colimits, by comparison with the chain `⊥ < y < ⊤`. Condition (∗) fails for `y`, because
`e ⊓ y = ⊥`, while the homotopy product of `e` and `y` is `y`. So this model category is not
right proper.
-/

open CategoryTheory HomotopicalAlgebra HigherToposTheory

namespace HigherToposTheoryExamples.HomotopyColimitMultiplicationInvariance

/-- The category of the poset, not the product category of the two factors. -/
local instance : SmallCategory (Bool × Bool) := Preorder.smallCategory _

noncomputable local instance : ModelCategory (Bool × Bool) :=
  GaloisModel.modelStructure chainReflection.gc

noncomputable local instance : ModelCategory (Fin 3) := trivialModelStructure (Fin 3)

local instance : IsLocallyPresentable.{0} (Bool × Bool) :=
  HomotopyLeftKanReplacement.isLocallyPresentable_of_finite _

local instance : IsLocallyPresentable.{0} (Fin 3) :=
  HomotopyLeftKanReplacement.isLocallyPresentable_of_finite _

/-- The map `e ≤ ⊤` is a weak equivalence, and `⊥ ≤ y` is not. -/
example : WeakEquivalence (homOfLE (by decide) : ((true, false) : Bool × Bool) ⟶ (true, true)) ∧
    ¬ WeakEquivalence (homOfLE (by decide) : ((false, false) : Bool × Bool) ⟶ (false, true)) := by
  rw [GaloisModel.weakEquivalence_iff chainReflection.gc,
    GaloisModel.weakEquivalence_iff chainReflection.gc]
  decide

/-- The object `e` is the only one which is not fibrant. -/
theorem isFibrant_iff_ne (x : Bool × Bool) : IsFibrant x ↔ x ≠ (true, false) := by
  rw [GaloisModel.isFibrant_iff chainReflection.gc]
  revert x
  decide

/-- Homotopy products with fibrant objects preserve homotopy colimits, by the corrected form of
HTT Remark A.3.6.7 and the distributive law in the chain. -/
theorem homotopyProduct (x : Bool × Bool) (hx : IsFibrant x) :
    HomotopyProductPreservesHomotopyColimits.{0} x :=
  (forall_homotopyProductPreservesHomotopyColimits_iff_of_quillenEquivalence
    (GaloisModel.isQuillenAdjunction chainReflection.gc) isCombinatorialModelCategory_of_small
    isCombinatorialModelCategory_of_small (GaloisModel.isEquivalence_leftDerived chainReflection)).1
    (fun y _ ↦ (multiplicationPreservesHomotopyColimits_trivialModelStructure y).homotopyProduct
      isCombinatorialModelCategory_of_small) x hx

/-- Condition (∗) fails for `y`. -/
theorem not_multiplication :
    ¬ MultiplicationPreservesHomotopyColimits.{0} ((false, true) : Bool × Bool) := fun h ↦ by
  have := GaloisModel.map_inf_of_multiplicationPreservesHomotopyColimits chainReflection 1 h
    (true, false)
  revert this
  decide

/-- The model category is not right proper: otherwise the two conditions would agree. -/
example : ¬ IsRightProper (Bool × Bool) := fun _ ↦ by
  have hy : IsFibrant ((false, true) : Bool × Bool) := (isFibrant_iff_ne _).2 (by decide)
  exact not_multiplication ((multiplicationPreservesHomotopyColimits_iff_homotopyProduct
    isCombinatorialModelCategory_of_small _).2 (homotopyProduct _ hy))

end HigherToposTheoryExamples.HomotopyColimitMultiplicationInvariance
