module

import HigherToposTheory.Chapter7.NegativeSphereHomotopyDimension

/-!
# Examples for the `n = -1` and `n ≥ -1` HTT Corollary 7.2.3.7 equivalences

Discriminating regression examples exercising
`HigherToposTheory.Chapter7.NegativeSphereHomotopyDimension` on real Book objects
(`sheavesOfSpace (ULift X) spaces`, actual final objects `IsFinal`, and the actual bottom open
subterminal `openSubterminal ⊥`):

- **Positive witness (`Empty`, and `ULift.{u} Empty`):** `Shv(Empty)` has a final object, satisfies
  `HasHomotopyDimensionLE ... t ⊥` at every (and any chosen) final object, receives an edge from
  `t` into `openSubterminal ⊥`, has `coveringDim Empty = ⊥`, and satisfies
  `HasSphereExtensionPropertyWithBot Empty m` for every `m : WithBot ℕ`.
- **Discriminating control (`Bool`):** `Bool` is nonempty, discrete, paracompact Hausdorff of
  covering dimension `0`. By `coveringDim_homotopyDim_sphereExtension_withBot_tfae` at `n = 0`,
  `Shv(ULift Bool)` has homotopy dimension `≤ 0` and `Bool` has `HasSphereExtensionPropertyWithBot`
  for all `m ≥ 0`. Yet at `n = ⊥` (`-1`), ALL THREE conditions fail: `coveringDim Bool ≠ ⊥`,
  `¬ HasHomotopyDimensionLE ... t ⊥` (witnessed directly by the absence of an edge
  `t ⟶ openSubterminal ⊥`), and `¬ HasSphereExtensionPropertyWithBot Bool ⊥`.
- **Non-Hausdorff control (indiscrete `Bool`):** `coveringDim_homotopyDim_sphereExtension_bot_tfae`
  applies with no separation or paracompactness hypothesis.
- **Unchanged natural-number API:** compatibility between `HasSphereExtensionPropertyWithBot` at
  `(0 : ℕ)` and the unchanged `coveringDim_homotopyDim_sphereExtension_tfae` on `Bool`.
-/

open HigherToposTheory SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)

universe u

namespace HigherToposTheory.Examples.NegativeSphereHomotopyDimension

noncomputable section

/-- Positive witness for `Empty`: all three conditions of HTT Corollary 7.2.3.7 hold at `n = ⊥`
(`-1`), a final object of `Shv(ULift Empty)` exists, and the actual bottom open subterminal
`openSubterminal ⊥` receives an edge from every final object. -/
theorem empty_satisfies_cor_7_2_3_7_bot :
    coveringDim Empty = ⊥ ∧
      (∃ t, IsFinal (sheavesOfSpace (ULift.{1} Empty) spaces.{0} : SSet.{1}) t ∧
        HasHomotopyDimensionLE (sheavesOfSpace (ULift.{1} Empty) spaces.{0} : SSet.{1}) t ⊥ ∧
        Nonempty (Edge t (openSubterminal (⊥ : Opens (ULift.{1} Empty))))) ∧
      (∀ t, IsFinal (sheavesOfSpace (ULift.{1} Empty) spaces.{0} : SSet.{1}) t →
        HasHomotopyDimensionLE (sheavesOfSpace (ULift.{1} Empty) spaces.{0} : SSet.{1}) t ⊥) ∧
      (∀ m : WithBot ℕ, (⊥ : WithBot ℕ) ≤ m → HasSphereExtensionPropertyWithBot Empty m) := by
  have hbot := coveringDim_homotopyDim_sphereExtension_bot_tfae Empty
  have hEmpty : IsEmpty Empty := inferInstance
  obtain ⟨t, ht, hdim⟩ := (hbot.out 3 6).2 hEmpty
  refine ⟨(hbot.out 1 6).2 hEmpty,
    ⟨t, ht, hdim, (nonempty_edge_openSubterminal_bot_iff_isEmpty ht).2 hEmpty⟩,
    (hbot.out 2 6).2 hEmpty,
    (hbot.out 4 6).2 hEmpty⟩

/-- Universe-polymorphic positive witness on `ULift.{u} Empty` via the unified `WithBot ℕ` TFAE
at `n = ⊥`. -/
theorem ulift_empty_withBot_tfae_bot :
    (∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} (ULift.{u} Empty)) spaces.{u} : SSet.{u + 1}) t →
      HasHomotopyDimensionLE
        (sheavesOfSpace (ULift.{u + 1} (ULift.{u} Empty)) spaces.{u} : SSet.{u + 1}) t ⊥) ∧
    (∀ m : WithBot ℕ, (⊥ : WithBot ℕ) ≤ m →
      HasSphereExtensionPropertyWithBot (ULift.{u} Empty) m) := by
  have hTFAE := coveringDim_homotopyDim_sphereExtension_withBot_tfae (X := ULift.{u} Empty) ⊥
  have hdim : coveringDim (ULift.{u} Empty) ≤ (⊥ : WithBot ℕ).map fun k : ℕ ↦ (k : ℕ∞) := by
    simp [(coveringDim_eq_bot_iff (ULift.{u} Empty)).2 inferInstance]
  exact ⟨(hTFAE.out 1 2).1 hdim, (hTFAE.out 1 3).1 hdim⟩

/-- Discriminating control (`Bool`): `Bool` is paracompact Hausdorff of covering dimension `0`, so
HTT Corollary 7.2.3.7 holds at `n = (0 : ℕ)` (both in the unified `WithBot ℕ` form and the original
natural-number form), while ALL THREE conditions fail at `n = ⊥` (`-1`), and `openSubterminal ⊥`
has no global section from any final object. -/
theorem bool_exact_zero_vs_bot :
    (coveringDim Bool ≤ ((0 : ℕ) : WithBot ℕ).map fun k : ℕ ↦ (k : ℕ∞)) ∧
      (∀ t, IsFinal (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}) t →
        HasHomotopyDimensionLE
            (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}) t ((0 : ℕ) : WithBot ℕ) ∧
          ¬ HasHomotopyDimensionLE
            (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}) t ⊥ ∧
          ¬ Nonempty (Edge t (openSubterminal (⊥ : Opens (ULift.{1} Bool))))) ∧
      (∀ m : WithBot ℕ, ((0 : ℕ) : WithBot ℕ) ≤ m → HasSphereExtensionPropertyWithBot Bool m) ∧
      ¬ HasSphereExtensionPropertyWithBot Bool ⊥ ∧
      coveringDim Bool ≠ ⊥ := by
  have h0 : coveringDim Bool ≤ ((0 : ℕ) : WithBot ℕ).map fun k : ℕ ↦ (k : ℕ∞) :=
    (coveringDim_le_nat_iff Bool 0).2 (hasCoveringDimLE_zero_of_discrete Bool)
  have hTFAE0 := coveringDim_homotopyDim_sphereExtension_withBot_tfae (X := Bool) (0 : ℕ)
  have hTFAEbot := coveringDim_homotopyDim_sphereExtension_bot_tfae Bool
  have hNotEmpty : ¬ IsEmpty Bool := not_isEmpty_iff.2 ⟨true⟩
  have hTFAE0_12 := hTFAE0.out 1 2
  have hTFAE0_13 := hTFAE0.out 1 3
  have hTFAEbot_56 := hTFAEbot.out 5 6
  have hTFAEbot_16 := hTFAEbot.out 1 6
  refine ⟨h0, fun t ht ↦ ⟨hTFAE0_12.1 h0 t ht, ?_, ?_⟩,
    hTFAE0_13.1 h0,
    fun h ↦ hNotEmpty (hTFAEbot_56.1 h),
    fun h ↦ hNotEmpty (hTFAEbot_16.1 h)⟩
  · intro hbot
    exact hNotEmpty ((hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty ht).1 hbot)
  · intro hedge
    exact hNotEmpty ((nonempty_edge_openSubterminal_bot_iff_isEmpty ht).1 hedge)

/-- Compatibility with the unchanged natural-number TFAE on `Bool`: the natural-number sphere
extension property for every `m ≥ 0` agrees with `HasSphereExtensionPropertyWithBot Bool m`. -/
theorem bool_natural_tfae_unchanged (m : ℕ) :
    HasSphereExtensionProperty Bool m ∧ HasSphereExtensionPropertyWithBot Bool m := by
  have hnat := coveringDim_homotopyDim_sphereExtension_tfae (X := Bool) 0
  have hnat13 := hnat.out 1 3
  have h := hnat13.1 (hasCoveringDimLE_zero_of_discrete Bool) m (Nat.zero_le m)
  exact ⟨h, h⟩

/-- Non-Hausdorff control: `Bool` with the indiscrete topology `⊤` is neither Hausdorff nor
paracompact-Hausdorff, yet `coveringDim_homotopyDim_sphereExtension_bot_at_tfae` still applies at
any chosen final object `t` of `Shv(ULift Bool)` and refutes all `n = -1` conditions. -/
theorem indiscrete_bool_bot_at_tfae :
    letI : TopologicalSpace Bool := ⊤
    ∀ t, IsFinal (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}) t →
      ¬ HasHomotopyDimensionLE (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}) t ⊥ ∧
      ¬ HasSphereExtensionPropertyWithBot Bool ⊥ ∧
      coveringDim Bool ≠ ⊥ := by
  let _ : TopologicalSpace Bool := ⊤
  intro t ht
  have hbot := coveringDim_homotopyDim_sphereExtension_bot_at_tfae ht
  have hNotEmpty : ¬ IsEmpty Bool := not_isEmpty_iff.2 ⟨true⟩
  exact ⟨fun h ↦ hNotEmpty ((hbot.out 2 5).1 h),
    fun h ↦ hNotEmpty ((hbot.out 4 5).1 h),
    fun h ↦ hNotEmpty ((hbot.out 1 5).1 h)⟩

end

end HigherToposTheory.Examples.NegativeSphereHomotopyDimension
