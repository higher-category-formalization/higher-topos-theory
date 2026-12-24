module

import HigherToposTheory.Chapter7.CompactMetricTowerRealization
import HigherToposTheory.Chapter7.CoveringDimensionSpheres

/-!
# Concrete Witnesses for Compact Metric Inverse-Limit Realization (HTT Remark 7.2.3.3 Correction)

Exercises `compact_metric_isLimit` on both a nontrivial 1-dimensional compact metric space
(`unitInterval`) and empty compact metric spaces (including `(∅ : Set ℝ)` and any empty compact
metric space in an arbitrary universe `Type u`), verifying that the hypotheses are satisfiable
without universe restriction.
-/

open CategoryTheory CategoryTheory.Limits Opposite unitInterval
open HigherToposTheory HigherToposTheory.CompactMetricTower

universe u

namespace HigherToposTheory.Examples.CompactMetricTowerRealization

/-- The unit interval `I` (1-dimensional compact metric space) admits a `TopCat` inverse-limit
presentation by finite 1-dimensional real face complexes. -/
example :
    ∃ (s : ℕ → Stage I 1) (b : ∀ j, C((s (j + 1)).Space, (s j).Space))
      (c : Cone (diagram (P := fun j => (s j).Space) b)),
      Nonempty (IsLimit c) ∧ Nonempty (I ≃ₜ c.pt) ∧
      ∀ j, Nonempty (((diagram (P := fun j => (s j).Space) b).obj (op j) : Type) ≃ₜ
        complex (s j).faces) ∧
        ∀ F ∈ (s j).faces, F.card ≤ 2 :=
  compact_metric_isLimit hasCoveringDimLE_one_unitInterval

/-- Empty compact metric spaces (in an arbitrary universe `Type u`) are also covered by
`compact_metric_isLimit`. -/
example (X : Type u) [MetricSpace X] [CompactSpace X] [IsEmpty X] (n : ℕ) :
    ∃ (s : ℕ → Stage X n) (b : ∀ j, C((s (j + 1)).Space, (s j).Space))
      (c : Cone (diagram (P := fun j => (s j).Space) b)),
      Nonempty (IsLimit c) ∧ Nonempty (X ≃ₜ c.pt) ∧
      ∀ j, Nonempty (((diagram (P := fun j => (s j).Space) b).obj (op j) : Type) ≃ₜ
        complex (s j).faces) ∧
        ∀ F ∈ (s j).faces, F.card ≤ n + 1 :=
  compact_metric_isLimit fun _ _ _ _ =>
    ⟨fun _ => ∅, fun _ => isOpen_empty, by ext x; exact isEmptyElim x,
      fun _ => Set.empty_subset _, hasCoverOrderLE_iff_forall_notMem.mpr fun x => isEmptyElim x⟩

/-- Concrete empty compact metric witness `(∅ : Set ℝ)`. -/
example (n : ℕ) :
    ∃ (s : ℕ → Stage (∅ : Set ℝ) n) (b : ∀ j, C((s (j + 1)).Space, (s j).Space))
      (c : Cone (diagram (P := fun j => (s j).Space) b)),
      Nonempty (IsLimit c) ∧ Nonempty ((∅ : Set ℝ) ≃ₜ c.pt) ∧
      ∀ j, Nonempty (((diagram (P := fun j => (s j).Space) b).obj (op j) : Type) ≃ₜ
        complex (s j).faces) ∧
        ∀ F ∈ (s j).faces, F.card ≤ n + 1 :=
  compact_metric_isLimit fun _ _ _ _ =>
    ⟨fun _ => ∅, fun _ => isOpen_empty, by ext x; exact isEmptyElim x,
      fun _ => Set.empty_subset _, hasCoverOrderLE_iff_forall_notMem.mpr fun x => isEmptyElim x⟩

end HigherToposTheory.Examples.CompactMetricTowerRealization
