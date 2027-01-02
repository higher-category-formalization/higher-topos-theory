module

import HigherToposTheory.Chapter7.GeometricProperConverse
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Examples for `HigherToposTheory.Chapter7.GeometricProperConverse`

The corrected converse of HTT Theorem 7.3.1.16 detects non-proper geometric morphisms. The two
examples fail properness for different reasons, one for each of the two laws.

1. `natToPoint`: the map from the discrete space `ℕ` to a point. It is a closed map, but its
   fibre is not compact. The geometric morphism `Shv(ℕ) ⟶ 𝒮` is not proper.
2. `natToOnePoint`: the inclusion of `ℕ` into its one-point compactification. Its fibres are
   compact, but it is not a closed map. The geometric morphism is not proper.
3. For both maps the source is completely regular and the target is T₀, so the equivalence
   `isProperGeometricMorphism_iff_isProperMap` applies.
-/

open CategoryTheory TopologicalSpace Topology
open HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.GeometricProperConverse

universe u

namespace GeometricProperConverseExamples

/-- The map from the discrete space `ℕ` to a point. -/
def natToPoint : C(ULift.{u + 1} ℕ, PUnit.{u + 2}) :=
  ⟨fun _ ↦ PUnit.unit, continuous_const⟩

/-- The fibre of `natToPoint` is not compact, so the map is not proper. -/
theorem not_isProperMap_natToPoint : ¬ IsProperMap natToPoint.{u} := by
  intro h
  have hc : IsCompact (natToPoint.{u} ⁻¹' {PUnit.unit}) :=
    h.isCompact_preimage isCompact_singleton
  exact Set.infinite_univ (hc.finite_of_discrete.subset fun _ _ ↦ rfl)

/-- The global sections geometric morphism of an infinite discrete space is not proper. -/
theorem not_isProperGeometricMorphism_natToPoint :
    ¬ IsProperGeometricMorphism (sheafGeometricMorphism natToPoint.{u}) :=
  fun h ↦ not_isProperMap_natToPoint (isProperMap_of_isProperGeometricMorphism h)

/-- The inclusion of `ℕ` into its one-point compactification. -/
def natToOnePoint : C(ULift.{u + 1} ℕ, ULift.{u + 1} (OnePoint ℕ)) :=
  ⟨fun n ↦ ULift.up (n.down : OnePoint ℕ), by fun_prop⟩

/-- The image of `natToOnePoint` is dense and omits the point at infinity, so the map is not
closed. -/
theorem not_isProperMap_natToOnePoint : ¬ IsProperMap natToOnePoint.{u} := by
  intro h
  have hclosed : IsClosed (Set.range natToOnePoint.{u}) := h.isClosedMap.isClosed_range
  have hdense : DenseRange natToOnePoint.{u} :=
    (Homeomorph.ulift.symm.surjective.denseRange.comp OnePoint.denseRange_coe
      Homeomorph.ulift.symm.continuous).comp Homeomorph.ulift.surjective.denseRange
        (Homeomorph.ulift.symm.continuous.comp OnePoint.continuous_coe)
  obtain ⟨n, hn⟩ : ULift.up (OnePoint.infty : OnePoint ℕ) ∈ Set.range natToOnePoint.{u} := by
    rw [← hclosed.closure_eq, hdense.closure_range]
    trivial
  exact OnePoint.coe_ne_infty _ (congrArg ULift.down hn)

/-- The geometric morphism of the inclusion of `ℕ` into its one-point compactification is not
proper. -/
theorem not_isProperGeometricMorphism_natToOnePoint :
    ¬ IsProperGeometricMorphism (sheafGeometricMorphism natToOnePoint.{u}) :=
  fun h ↦ not_isProperMap_natToOnePoint (isProperMap_of_isProperGeometricMorphism h)

/-- Both statements through the equivalence for completely regular sources. -/
example : ¬ IsProperGeometricMorphism (sheafGeometricMorphism natToPoint.{u}) ∧
    ¬ IsProperGeometricMorphism (sheafGeometricMorphism natToOnePoint.{u}) :=
  ⟨fun h ↦ not_isProperMap_natToPoint (isProperGeometricMorphism_iff_isProperMap.1 h),
    fun h ↦ not_isProperMap_natToOnePoint (isProperGeometricMorphism_iff_isProperMap.1 h)⟩

end GeometricProperConverseExamples
