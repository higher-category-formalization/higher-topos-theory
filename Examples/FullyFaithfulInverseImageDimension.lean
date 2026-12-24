module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.FullyFaithfulInverseImageDimension
import HigherToposTheory.Chapter7.SphereExtensionHomotopyDimension
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

/-!
# Examples for dimensions and fully faithful inverse images

1. The projection `I × I ⟶ I` of the square has fully faithful inverse image. So `Shv(I × I)` does
   not have homotopy dimension `≤ 0`, because `Shv(I)` does not.
2. There is a continuous surjection from the Cantor space `ℕ → Bool` onto the interval `I`. It is
   proper, and it raises the dimension from `0` to `1`. So in HTT Proposition 7.3.6.9 the condition
   that `p^*` is fully faithful cannot be replaced by the condition that `p` is proper and
   surjective. It follows that every continuous map from the Cantor space to `I` has a fibre which
   does not have trivial shape.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial unitInterval

namespace Examples.FullyFaithfulInverseImageDimension

theorem not_hasCoveringDimLE_zero_interval : ¬ HasCoveringDimLE I 0 := fun h ↦
  have : Nontrivial I := ⟨⟨0, 1, zero_ne_one⟩⟩
  not_hasFiniteCoveringDimLE_zero I h.toFinite

/-! ### The square -/

/-- `Shv(I × I)` does not have homotopy dimension `≤ 0`. -/
example {t : (sheavesOfSpace (ULift.{1} (I × I)) spaces.{0} : SSet.{1}) _⦋0⦌} (ht : IsFinal _ t) :
    ¬ HasHomotopyDimensionLE (sheavesOfSpace (ULift.{1} (I × I)) spaces.{0} : SSet.{1}) t
      ((0 : ℕ) : WithBot ℕ) := fun h ↦ by
  obtain ⟨t', ht'⟩ := exists_isFinal_sheavesOfSpace (C := spaces.{0}) (X := ULift.{1} I)
    ⟨_, isFinal_onePointSpace⟩
  exact not_hasCoveringDimLE_zero_interval ((exists_hasHomotopyDimensionLE_sheavesOfSpace_iff 0).1
    ⟨t', ht', hasHomotopyDimensionLE_sheavesOfSpace_of_isFullyFaithful_sheafPullback
      (isFullyFaithful_sheafPullback_fst hasCoveringDimLE_one_unitInterval
        hasTrivialSheafShape_unitInterval) ht ht' h⟩)

/-! ### The Cantor space -/

theorem hasCoveringDimLE_zero_cantor : HasCoveringDimLE (ℕ → Bool) 0 :=
  hasCoveringDimLE_zero_of_compact_t2_totallyDisconnected _

/-- The inverse image along a continuous map from the Cantor space to `I` is not fully faithful. -/
theorem not_isFullyFaithful_sheafPullback_cantor (p : C(ℕ → Bool, I)) :
    ¬ SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{0, 1} p)) := fun h ↦
  not_hasCoveringDimLE_zero_interval
    (hasCoveringDimLE_zero_cantor.of_isFullyFaithful_sheafPullback h)

/-- Every continuous map from the Cantor space to `I` has a fibre without trivial shape. -/
theorem exists_not_hasTrivialSheafShape_fibre_cantor (p : C(ℕ → Bool, I)) :
    ∃ y, ¬ HasTrivialSheafShape (ULift.{1} (p ⁻¹' {y})) := by
  by_contra! h
  exact not_isFullyFaithful_sheafPullback_cantor p
    ((isFullyFaithful_sheafPullback_iff_forall_hasTrivialSheafShape
      hasCoveringDimLE_one_unitInterval p.continuous.isProperMap).2 h)

/-- A proper surjection can raise the dimension. -/
example : ∃ p : C(ℕ → Bool, I), IsProperMap p ∧ Function.Surjective p ∧
    HasCoveringDimLE (ℕ → Bool) 0 ∧ ¬ HasCoveringDimLE I 0 := by
  obtain ⟨p, hp, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact I
  exact ⟨⟨p, hp⟩, hp.isProperMap, hsurj, hasCoveringDimLE_zero_cantor,
    not_hasCoveringDimLE_zero_interval⟩

end Examples.FullyFaithfulInverseImageDimension
