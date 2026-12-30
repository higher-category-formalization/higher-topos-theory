module

import HigherToposTheory.Chapter7.CellLikeProperMorphisms
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.LocalCoveringDimension
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Cell-like morphisms over the rational numbers, and a morphism which is not proper

HTT Corollary 7.3.6.5 for a base which is not locally compact, and a consequence for the unit
interval.

1. The space `ℚ` is paracompact Hausdorff of covering dimension `0`, and it is not locally compact.
2. The reflection `x ↦ -x` of `ℚ` gives a cell-like morphism, by the corollary.
3. The projection `ℚ × {0, 1} ⟶ ℚ` does not, since its fibres are not connected.
4. Let `I'` be the unit interval with the discrete topology. The fibres of the bijection `I' ⟶ I`
  are points, but `p^*` is not fully faithful. So `p_*` is not a proper geometric morphism. The
  properness of `p_*` cannot be dropped in the corollary.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.CellLikeFiberVsToposComparison SSet
open HigherToposTheory.CellLikeProperMorphisms HigherToposTheory.ProperGeometricMorphisms
open TopologicalSpace unitInterval

namespace Examples.CellLikeProperMorphisms

theorem not_locallyCompactSpace_rat : ¬ LocallyCompactSpace ℚ := by
  intro
  obtain ⟨K, hK, h⟩ := exists_compact_mem_nhds (0 : ℚ)
  have h' := mem_interior_iff_mem_nhds.2 h
  rw [Rat.interior_compact_eq_empty hK] at h'
  exact h'

/-- The equivalence of ∞-topoi given by a homeomorphism is proper. -/
theorem isProperGeometricMorphism_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} (e : C(X, Y)))) := by
  let f := uliftContinuousMap.{0, 1} (e : C(X, Y))
  let g := uliftContinuousMap.{0, 1} (e.symm : C(Y, X))
  have h₁ : sheafDirectImage f spaces.{0} ≫ sheafDirectImage g spaces.{0} = 𝟙 _ := by
    rw [← sheafDirectImage_comp, ← sheafDirectImage_id]
    exact congrArg (fun k ↦ sheafDirectImage k spaces.{0})
      (ContinuousMap.ext fun x ↦ congrArg ULift.up (e.symm_apply_apply x.down))
  have h₂ : sheafDirectImage g spaces.{0} ≫ sheafDirectImage f spaces.{0} = 𝟙 _ := by
    rw [← sheafDirectImage_comp, ← sheafDirectImage_id]
    exact congrArg (fun k ↦ sheafDirectImage k spaces.{0})
      (ContinuousMap.ext fun x ↦ congrArg ULift.up (e.apply_symm_apply x.down))
  have : IsIso (sheafGeometricMorphism f).pushforward := ⟨_, h₁, h₂⟩
  exact isProperGeometricMorphism_of_equivalence _ (categoricalEquivalences.of_isIso _)

/-- The fibres of a homeomorphism have trivial shape. -/
theorem hasTrivialSheafShape_fibre_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (y : Y) :
    HasTrivialSheafShape (ULift.{1} ((e : C(X, Y)) ⁻¹' {y})) := by
  have : Subsingleton ((e : C(X, Y)) ⁻¹' {y}) :=
    ⟨fun a b ↦ Subtype.ext (e.injective (a.2.trans b.2.symm))⟩
  have : Nonempty ((e : C(X, Y)) ⁻¹' {y}) := ⟨⟨e.symm y, e.apply_symm_apply y⟩⟩
  exact hasTrivialSheafShape_of_subsingleton

/-- The reflection `x ↦ -x` of `ℚ` gives a cell-like morphism of ∞-topoi. -/
theorem isToposCellLike_neg_rat : IsToposCellLike IsProperGeometricMorphism
    (sheafGeometricMorphism (uliftContinuousMap.{0, 1} (Homeomorph.neg ℚ : C(ℚ, ℚ)))) :=
  (isToposCellLike_iff_hasFiberwiseTrivialShape (hasCoveringDimLE_zero_of_zeroDimensionalSpace ℚ)
    (isProperGeometricMorphism_homeomorph _)).2 (hasTrivialSheafShape_fibre_homeomorph _)

/-- The projection `ℚ × {0, 1} ⟶ ℚ` does not give a cell-like morphism: its fibre over `0` has two
points. -/
theorem not_isToposCellLike_fst : ¬ IsToposCellLike IsProperGeometricMorphism
    (sheafGeometricMorphism (uliftContinuousMap.{0, 1} (.fst : C(ℚ × Bool, ℚ)))) := by
  intro h
  let F := ((.fst : C(ℚ × Bool, ℚ)) ⁻¹' {0} : Set (ℚ × Bool))
  have : ConnectedSpace (ULift.{1} F) :=
    connectedSpace_of_hasTrivialSheafShape (hasFiberwiseTrivialShape_of_isToposCellLike h 0)
  have hf : Continuous fun x : ULift.{1} F ↦ x.down.1.2 := by fun_prop
  exact Bool.false_ne_true (hf.isConst_of_preconnectedSpace ⟨⟨(0, false), rfl⟩⟩
    ⟨⟨(0, true), rfl⟩⟩)

/-- The direct image of the bijection from the discrete unit interval to `I` is not a proper
geometric morphism. -/
theorem not_isProperGeometricMorphism_discreteToUnitInterval : ¬ IsProperGeometricMorphism
    (sheafGeometricMorphism (uliftContinuousMap.{0, 1} discreteToUnitInterval)) := fun h ↦
  not_hasFullyFaithfulInverseImage_discreteToUnitInterval
    ((isToposCellLike_iff_hasFiberwiseTrivialShape hasCoveringDimLE_one_unitInterval h).2
      hasFiberwiseTrivialShape_discreteToUnitInterval).2

end Examples.CellLikeProperMorphisms
