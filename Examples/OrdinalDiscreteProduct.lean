module

public import HigherToposTheory.Chapter7.HeytingPushforwardCounterexample

import Mathlib.Topology.Clopen

/-!
# A threshold embedding of the ordinal space below `ω₁`

The clopen initial segments give a topological embedding into a product of copies of
the discrete space `Bool`. The tuple at the endpoint `ω₁` lies in the closure of the
range and is missing from the range. The threshold coordinates
come from Yonoha's [Hub #4069 example](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4069#issuecomment-8038101907).
-/

public section

open Topology
open HigherToposTheory.HeytingPushforwardCounterexample

universe u

namespace HigherToposTheory.Examples.OrdinalDiscreteProduct

private noncomputable abbrev BelowOmegaOne := Set.Iio (Ordinal.omega.{u} 1)
private noncomputable abbrev ThroughOmegaOne := Set.Iic (Ordinal.omega.{u} 1)

private noncomputable def thresholds (x : ThroughOmegaOne.{u}) (a : BelowOmegaOne.{u}) : Bool :=
  (Set.Iic a.val).boolIndicator x.val

private theorem thresholds_isEmbedding :
    IsEmbedding (thresholds : ThroughOmegaOne.{u} → BelowOmegaOne.{u} → Bool) := by
  have hContinuous : Continuous (thresholds : ThroughOmegaOne.{u} → BelowOmegaOne.{u} → Bool) := by
    apply continuous_pi
    intro a
    have hClopen : IsClopen (Set.Iic a.val) := ⟨isClosed_Iic, SuccOrder.isOpen_Iic⟩
    exact ((continuous_boolIndicator_iff_isClopen _).2 hClopen).comp continuous_subtype_val
  have separates (x y : ThroughOmegaOne.{u}) (hxy : x.val < y.val) :
      thresholds x ≠ thresholds y := by
    intro h
    let a : BelowOmegaOne.{u} := ⟨x.val, hxy.trans_le y.2⟩
    have hx : thresholds x a = true :=
      (Set.mem_iff_boolIndicator _ _).1 (Set.mem_Iic.2 le_rfl)
    have hy : thresholds y a = false :=
      (Set.notMem_iff_boolIndicator _ _).1 (not_le_of_gt hxy)
    have hBits : true = false := hx.symm.trans ((congrFun h a).trans hy)
    cases hBits
  have hInjective : Function.Injective (thresholds : ThroughOmegaOne.{u} → BelowOmegaOne.{u} → Bool) := by
    intro x y hxy
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with hlt | heq | hgt
    · exact (separates x y hlt hxy).elim
    · exact heq
    · exact (separates y x hgt hxy.symm).elim
  have : CompactSpace OmegaOneInterval.{u} := compactSpace_omegaOneInterval
  have : CompactSpace ThroughOmegaOne.{u} := omegaOneHomeo.symm.compactSpace
  exact (hContinuous.isClosedEmbedding hInjective).isEmbedding

/-- The ordinal space below `ω₁` embeds in a Boolean product with a nonclosed range. -/
theorem omegaOne_thresholds_have_nonclosed_range :
    ∃ f : Set.Iio (Ordinal.omega.{u} 1) → Set.Iio (Ordinal.omega.{u} 1) → Bool,
      IsEmbedding f ∧ ¬ IsClosed (Set.range f) := by
  let inclusion : BelowOmegaOne.{u} → ThroughOmegaOne.{u} :=
    Set.inclusion Set.Iio_subset_Iic_self
  let f : BelowOmegaOne.{u} → BelowOmegaOne.{u} → Bool := thresholds ∘ inclusion
  have hf : IsEmbedding f :=
    thresholds_isEmbedding.comp (IsEmbedding.inclusion Set.Iio_subset_Iic_self)
  let endpoint : ThroughOmegaOne.{u} := ⟨Ordinal.omega.{u} 1, Set.mem_Iic.mpr le_rfl⟩
  have hRange : (Subtype.val '' Set.range inclusion : Set Ordinal.{u}) =
      Set.Iio (Ordinal.omega.{u} 1) := by
    rw [← Set.range_comp]
    exact Subtype.range_coe
  have hEndpoint : endpoint ∈ closure (Set.range inclusion) := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, hRange]
    have hLimit := Cardinal.isSuccLimit_omega (1 : Ordinal.{u})
    exact hLimit.isLUB_Iio.mem_closure hLimit.nonempty_Iio
  have hClosure : thresholds endpoint ∈ closure (Set.range f) := by
    change thresholds endpoint ∈ closure (Set.range (thresholds ∘ inclusion))
    rw [Set.range_comp]
    exact image_closure_subset_closure_image thresholds_isEmbedding.continuous
      ⟨endpoint, hEndpoint, rfl⟩
  refine ⟨f, hf, fun hClosed ↦ ?_⟩
  rw [hClosed.closure_eq] at hClosure
  obtain ⟨x, hx⟩ := hClosure
  exact x.2.ne (congrArg Subtype.val (thresholds_isEmbedding.injective hx))

end HigherToposTheory.Examples.OrdinalDiscreteProduct
