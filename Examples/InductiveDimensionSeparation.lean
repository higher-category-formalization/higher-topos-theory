module

import HigherToposTheory.Chapter7.InductiveDimensionSeparation

/-!
# Examples and Negative Controls for HTT Remark 7.2.3.4 (Coincidence and Non-Separable Separation)

Exercises the exported theorems of `HigherToposTheory.Chapter7.InductiveDimensionSeparation` on
concrete spaces:

1. **Separable metrizable positive witnesses (`unitInterval` and `ℝ`)**:
   - `hasClassicalDimLE_tfae_separable_metrizable` identifies all five finite-level predicates
     (`HasCoveringDimLE`, `HasFiniteCoveringDimLE`, `HasSmallInductiveDimLE`,
     `HasLargeInductiveDimLE`, `HasPrintedLargeInductiveDimLE`) at every level `n : ℕ`.
   - On both `unitInterval` and `ℝ`, all five hold at `n = 1` and fail at `n = 0`, matching the
     exact numerical evaluations `coveringDim = smallInductiveDim = largeInductiveDim = 1`.
2. **Compact Hausdorff 0-dimensional ambient space vs locally compact Hausdorff open subspace**:
   - On the compact Hausdorff space `OnePoint (ℕ → Bool) × OnePoint ℕ` (with discrete `ℕ → Bool`),
     `dim = ind = Ind = 0`.
   - On its open locally compact Hausdorff subspace `DeletedCompactPlank (ℕ → Bool)`,
     `smallInductiveDim = 0` while `largeInductiveDim = 1` and `coveringDim = 1` (witnessing
     non-separable divergence of `ind` from `Ind` and `dim` and failure of open-subspace heredity
     for `Ind` and `dim`).
3. **Literal printed p. 738 parenthetical wording vs classical Brouwer–Čech `Ind`**:
   - `exists_locallyCompactT2_printedLarge_ne_large` yields a locally compact Hausdorff space
     satisfying `HasSmallInductiveDimLE X 0` and `HasPrintedLargeInductiveDimLE X 1`, yet failing
     `HasLargeInductiveDimLE X 1` (`Ind ≥ 2`).
4. **Normal Hausdorff separation & Stone–Čech formal-property contrast (`DowkerSpace`)**:
   - `DowkerSpace` is `NormalSpace` and `T2Space`, with `smallInductiveDim DowkerSpace = 0`,
     `largeInductiveDim DowkerSpace = 1`, `¬ HasFiniteCoveringDimLE DowkerSpace 0`, and
     `HasFiniteCoveringDimLE DowkerSpace 1`.
   - Across Stone–Čech compactification (`StoneCech DowkerSpace`), covering dimension is preserved
     (`coveringDim (StoneCech DowkerSpace) = 1` via `hasFiniteCoveringDimLE_iff_coveringDim_stoneCech`),
     whereas small inductive dimension strictly jumps:
     `¬ HasSmallInductiveDimLE (StoneCech DowkerSpace) 0` and
     `smallInductiveDim DowkerSpace < smallInductiveDim (StoneCech DowkerSpace)`.
-/

open HigherToposTheory TopologicalSpace
open scoped Cardinal

namespace HigherToposTheory.Examples.InductiveDimensionSeparation

/-! ### 1. Positive separable metrizable witnesses: `unitInterval` and `ℝ` -/

example :
    coveringDim unitInterval = ((1 : ℕ∞) : WithBot ℕ∞) ∧
    smallInductiveDim unitInterval = ((1 : ℕ∞) : WithBot ℕ∞) ∧
    largeInductiveDim unitInterval = ((1 : ℕ∞) : WithBot ℕ∞) ∧
    HasPrintedLargeInductiveDimLE unitInterval 1 ∧
    ¬ HasPrintedLargeInductiveDimLE unitInterval 0 := by
  have hCov1 : HasCoveringDimLE unitInterval 1 :=
    (coveringDim_le_nat_iff unitInterval 1).mp (by rw [coveringDim_unitInterval]; exact le_rfl)
  have hNotCov0 : ¬ HasCoveringDimLE unitInterval 0 := by
    intro h0
    have hLe := (coveringDim_le_nat_iff unitInterval 0).mpr h0
    rw [coveringDim_unitInterval, WithBot.coe_le_coe] at hLe
    exact absurd (show (1 : ℕ) ≤ 0 by exact_mod_cast hLe) (by decide)
  exact ⟨coveringDim_unitInterval, smallInductiveDim_unitInterval, largeInductiveDim_unitInterval,
    ((hasClassicalDimLE_tfae_separable_metrizable unitInterval 1).out 1 5).mp hCov1,
    fun h0 ↦ hNotCov0
      (((hasClassicalDimLE_tfae_separable_metrizable unitInterval 0).out 5 1).mp h0)⟩

example :
    coveringDim ℝ = ((1 : ℕ∞) : WithBot ℕ∞) ∧
    smallInductiveDim ℝ = ((1 : ℕ∞) : WithBot ℕ∞) ∧
    largeInductiveDim ℝ = ((1 : ℕ∞) : WithBot ℕ∞) ∧
    HasPrintedLargeInductiveDimLE ℝ 1 ∧
    ¬ HasPrintedLargeInductiveDimLE ℝ 0 := by
  have hCov1 : HasCoveringDimLE ℝ 1 :=
    (coveringDim_le_nat_iff ℝ 1).mp (by rw [coveringDim_real]; exact le_rfl)
  have hNotCov0 : ¬ HasCoveringDimLE ℝ 0 := by
    intro h0
    have hLe := (coveringDim_le_nat_iff ℝ 0).mpr h0
    rw [coveringDim_real, WithBot.coe_le_coe] at hLe
    exact absurd (show (1 : ℕ) ≤ 0 by exact_mod_cast hLe) (by decide)
  exact ⟨coveringDim_real, smallInductiveDim_real, largeInductiveDim_real,
    ((hasClassicalDimLE_tfae_separable_metrizable ℝ 1).out 1 5).mp hCov1,
    fun h0 ↦ hNotCov0
      (((hasClassicalDimLE_tfae_separable_metrizable ℝ 0).out 5 1).mp h0)⟩

/-! ### 2. Locally compact Hausdorff separation on `DeletedCompactPlank (ℕ → Bool)` -/

example :
    ∃ (κ : Type) (_ : TopologicalSpace κ),
      DiscreteTopology κ ∧
      HasCoveringDimLE (OnePoint κ × OnePoint ℕ) 0 ∧
      HasSmallInductiveDimLE (OnePoint κ × OnePoint ℕ) 0 ∧
      HasLargeInductiveDimLE (OnePoint κ × OnePoint ℕ) 0 ∧
      LocallyCompactSpace (DeletedCompactPlank κ) ∧
      smallInductiveDim (DeletedCompactPlank κ) = ((0 : ℕ∞) : WithBot ℕ∞) ∧
      largeInductiveDim (DeletedCompactPlank κ) = ((1 : ℕ∞) : WithBot ℕ∞) ∧
      coveringDim (DeletedCompactPlank κ) = ((1 : ℕ∞) : WithBot ℕ∞) := by
  let κ : Type := ℕ → Bool
  let : TopologicalSpace κ := ⊥
  let : DiscreteTopology κ := ⟨rfl⟩
  have hκ : ¬ Countable κ := by
    intro hCount
    have hLe : #(ℕ → Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hCount
    have hLt : ℵ₀ < #(ℕ → Bool) := by
      simpa only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_denumerable,
        Cardinal.lift_id] using Cardinal.cantor ℵ₀
    exact not_lt_of_ge hLe hLt
  have hAmb := hasCoveringDimLE_zero_onePoint_prod_nat κ
  exact ⟨κ, inferInstance, inferInstance, hAmb.1, hAmb.2.1, hAmb.2.2,
    locallyCompactSpace_deletedCompactPlank κ,
    smallInductiveDim_deletedCompactPlank κ,
    largeInductiveDim_deletedCompactPlank κ hκ,
    coveringDim_deletedCompactPlank κ hκ⟩

/-! ### 3. Literal printed p. 738 parenthetical wording vs classical `Ind` -/

example :
    ∃ (X : Type) (_ : TopologicalSpace X),
      LocallyCompactSpace X ∧ T2Space X ∧
      HasSmallInductiveDimLE X 0 ∧
      HasPrintedLargeInductiveDimLE X 1 ∧
      ¬ HasLargeInductiveDimLE X 1 :=
  exists_locallyCompactT2_printedLarge_ne_large

/-! ### 4. Normal Hausdorff separation and Stone–Čech contrast on `DowkerSpace` -/

example :
    NormalSpace DowkerSpace ∧
    T2Space DowkerSpace ∧
    smallInductiveDim DowkerSpace = ((0 : ℕ∞) : WithBot ℕ∞) ∧
    largeInductiveDim DowkerSpace = ((1 : ℕ∞) : WithBot ℕ∞) ∧
    ¬ HasFiniteCoveringDimLE DowkerSpace 0 ∧
    HasFiniteCoveringDimLE DowkerSpace 1 ∧
    coveringDim (StoneCech DowkerSpace) = ((1 : ℕ∞) : WithBot ℕ∞) ∧
    ¬ HasSmallInductiveDimLE (StoneCech DowkerSpace) 0 ∧
    smallInductiveDim DowkerSpace < smallInductiveDim (StoneCech DowkerSpace) :=
  ⟨normalSpace_dowkerSpace,
   t2Space_dowkerSpace,
   smallInductiveDim_dowkerSpace,
   largeInductiveDim_dowkerSpace,
   not_hasFiniteCoveringDimLE_zero_dowkerSpace,
   hasFiniteCoveringDimLE_one_dowkerSpace,
   coveringDim_stoneCech_dowkerSpace,
   not_hasSmallInductiveDimLE_zero_stoneCech_dowkerSpace,
   smallInductiveDim_dowkerSpace_lt_stoneCech⟩

end HigherToposTheory.Examples.InductiveDimensionSeparation
