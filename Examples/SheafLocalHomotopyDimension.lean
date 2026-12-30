module

import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.SheafLocalHomotopyDimension
import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Sheaf topoi which are locally of finite homotopy dimension

1. The Sierpinski space is finite, so its ∞-topos of sheaves is locally of homotopy dimension at
   most `0`. By HTT Corollary 7.2.1.17 it has enough points, although the space is not Hausdorff.
2. Let `N` be the set of natural numbers, where a subset is open if it is closed under passage to
   smaller numbers. This space is not finite, but the smallest neighbourhood `{0, …, n}` of the
   point `n` is.
3. The real line has covering dimension `1`, so its ∞-topos of sheaves is locally of homotopy
   dimension at most `1`.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace

namespace HigherToposTheory.Examples.SheafLocalHomotopyDimension

/-- Sheaves on the Sierpinski space. -/
example : IsLocallyOfHomotopyDimensionLE.{0} (sheavesOfSpace (ULift.{1} Prop) spaces.{0}) 0 ∧
    HasEnoughPoints (sheavesOfSpace (ULift.{1} Prop) spaces.{0} : SSet.{1}) :=
  have h := isLocallyOfHomotopyDimensionLE_zero_of_forall_finite (X := ULift.{1} Prop)
    fun _ ↦ ⟨⊤, trivial, Set.toFinite _⟩
  ⟨h, h.hasEnoughPoints_sheavesOfSpace⟩

/-- The natural numbers, with the lower sets as open subsets. -/
abbrev N : Type 1 := ULift.{1} (Topology.WithLowerSet ℕ)

/-- Sheaves on the infinite space `N`. -/
example : IsLocallyOfHomotopyDimensionLE.{0} (sheavesOfSpace N spaces.{0}) 0 ∧
    HasEnoughPoints (sheavesOfSpace N spaces.{0} : SSet.{1}) := by
  have h := isLocallyOfHomotopyDimensionLE_zero_of_forall_finite (X := N) fun n ↦ by
    let T : Set (Topology.WithLowerSet ℕ) := Set.Iic n.down
    have hT : IsOpen T := Topology.IsLowerSet.isOpen_iff_isLowerSet.2 (IsLowerSet.Iic _)
    exact ⟨⟨ULift.down ⁻¹' T, hT.preimage continuous_uliftDown⟩, le_refl n.down,
      (Set.finite_Iic (α := ℕ) _).preimage ULift.down_injective.injOn⟩
  exact ⟨h, h.hasEnoughPoints_sheavesOfSpace⟩

/-- Sheaves on the real line. -/
example : IsLocallyOfHomotopyDimensionLE.{0} (sheavesOfSpace (ULift.{1} ℝ) spaces.{0}) (1 : ℕ) ∧
    HasEnoughPoints (sheavesOfSpace (ULift.{1} ℝ) spaces.{0} : SSet.{1}) :=
  have h := hasCoveringDimLE_one_real.isLocallyOfHomotopyDimensionLE_sheavesOfSpace
  ⟨h, h.hasEnoughPoints_sheavesOfSpace⟩

end HigherToposTheory.Examples.SheafLocalHomotopyDimension
