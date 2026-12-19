module

import HigherToposTheory.Chapter1.SmallLowerSets
import Mathlib.Order.Interval.Finset.Nat

open Set

namespace HigherToposTheory

local instance : Fact Cardinal.aleph0.{1}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩

private theorem smallPredecessors (a : ℕ × ℕ) :
    HasCardinalLT (Iio a) Cardinal.aleph0.{1} := by
  have h : (Iio a).Finite := (finite_Iic a).subset Iio_subset_Iic_self
  let : Finite (Iio a) := h
  exact hasCardinalLT_of_finite _ _ le_rfl

private def seed : Set (ℕ × ℕ) := {(1, 0), (0, 1)}

private theorem seedSmall : HasCardinalLT seed Cardinal.aleph0.{1} := by
  have h : seed.Finite := (finite_singleton _).insert _
  let : Finite seed := h
  exact hasCardinalLT_of_finite _ _ le_rfl

private def support : SmallLowerSet (ℕ × ℕ) Cardinal.aleph0.{1} :=
  smallLowerClosure smallPredecessors seedSmall

/-- The lower closure retains both incomparable generators and their common
lower point. Their common upper bound does not enter the closure. -/
example : (0, 0) ∈ support.val ∧ (1, 0) ∈ support.val ∧ (0, 1) ∈ support.val ∧
    (1, 1) ∉ support.val := by
  simp [support, smallLowerClosure, seed, mem_lowerClosure, Prod.le_def]

end HigherToposTheory
