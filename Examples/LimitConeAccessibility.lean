module

import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter5.LimitConeAccessibility
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# A countably infinite diagram and its original limit cone

In `N(WithTop ℕ)`, the diagram `n ↦ n + 1` on `N(ℕ)` has a limiting cone
with apex `1`. Its cone with apex `0` has the same base and lies outside the
image of the literal full inclusion. The inclusion is accessible by HTT
Example 5.4.7.9.
-/

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.LimitConeAccessibility

noncomputable section

private abbrev Index := ULift.{1} ℕ
private abbrev Values := ULift.{1} (WithTop ℕ)
private abbrev K : SSet.{1} := nerve Index
private abbrev C : SSet.{1} := nerve Values
private abbrev J : SSet.{1} := simplicialJoin Δ[0] K
private abbrev X : SSet.{1} := (ihom J).obj C
private abbrev D := fullSubcategory X (limitConeObjects K C)

private instance : FunctorToTypes.Small.{0} K := fun d ↦ by
  let e := ((EndpointChain.posetNerveULiftIso ℕ).app d).toEquiv
  exact small_of_injective (f := fun x ↦ (e.symm x).down)
    (ULift.down_injective.comp e.symm.injective)

private def diagram : K ⟶ C :=
  nerveMap (show Monotone (fun n : Index ↦ ULift.up (↑(n.down + 1) : WithTop ℕ)) from
    fun _ _ h ↦ WithTop.coe_le_coe.mpr (Nat.succ_le_succ h)).functor

private theorem diagram_value (k : K _⦋0⦌) :
    (posetNerveEval diagram k).down = ↑((nerveEquiv k).down + 1) := rfl

private def coneInput (a : Values) (ha : ∀ k, a ≤ posetNerveEval diagram k) :
    {pq : ((Δ[0] : SSet.{1}) ⟶ C) × (K ⟶ C) //
      ∀ l k, posetNerveEval pq.1 l ≤ posetNerveEval pq.2 k} :=
  ⟨(SSet.const (ComposableArrows.mk₀ a), diagram), fun _ k ↦ ha k⟩

private def cone (a : Values) (ha : ∀ k, a ≤ posetNerveEval diagram k) : J ⟶ C :=
  (nervePosetJoinHomEquiv _ _ _).symm (coneInput a ha)

private theorem cone_base (a : Values) (ha : ∀ k, a ≤ posetNerveEval diagram k) :
    simplicialJoinInr Δ[0] K ≫ cone a ha = diagram :=
  nervePosetJoinHomEquiv_symm_inr _

private theorem cone_apex (a : Values) (ha : ∀ k, a ≤ posetNerveEval diagram k) :
    leftConeApex (cone a ha) = a := by
  change posetNerveEval (simplicialJoinInl Δ[0] K ≫ cone a ha) (stdSimplex.obj₀Equiv.symm 0) = a
  rw [show simplicialJoinInl Δ[0] K ≫ cone a ha = (coneInput a ha).val.1
    from nervePosetJoinHomEquiv_symm_inl _]
  rfl

private theorem one_le_values (k : K _⦋0⦌) : ULift.up (1 : WithTop ℕ) ≤ posetNerveEval diagram k := by
  change (1 : WithTop ℕ) ≤ (posetNerveEval diagram k).down
  rw [diagram_value]
  exact WithTop.coe_le_coe.mpr (Nat.succ_le_succ (Nat.zero_le _))

private def limitCone : J ⟶ C := cone _ one_le_values

private def zeroCone : J ⟶ C :=
  cone (ULift.up (0 : WithTop ℕ)) (fun k ↦ le_trans (by decide) (one_le_values k))

private theorem image_inclusion_iff (c : J ⟶ C) :
    (∃ v : (D : SSet.{1}) _⦋0⦌, D.ι.app (op ⦋0⦌) v = functionSpaceVertexEquiv J C c) ↔
      IsLimitDiagram c := by
  have hmem : functionSpaceVertexEquiv J C c ∈ D.obj (op ⦋0⦌) ↔ IsLimitDiagram c := by
    rw [mem_fullSubcategory_obj_zero]
    change IsLimitDiagram ((functionSpaceVertexEquiv J C).symm (functionSpaceVertexEquiv J C c)) ↔
      IsLimitDiagram c
    rw [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨v, hv⟩
    exact hmem.1 (hv ▸ v.property)
  · intro hc
    exact ⟨⟨_, hmem.2 hc⟩, rfl⟩

/-- The literal inclusion sees the cone with greatest lower bound `1` on the
moving diagram `n ↦ n + 1`. It omits the cone on that diagram with apex `0`. -/
theorem limit_and_zero_apex :
    (posetNerveEval diagram (nerveEquiv.symm ⟨0⟩) ≠ posetNerveEval diagram (nerveEquiv.symm ⟨1⟩)) ∧
    (∃ v : (D : SSet.{1}) _⦋0⦌, D.ι.app (op ⦋0⦌) v = functionSpaceVertexEquiv J C limitCone) ∧
    ¬ (∃ v : (D : SSet.{1}) _⦋0⦌, D.ι.app (op ⦋0⦌) v = functionSpaceVertexEquiv J C zeroCone) := by
  refine ⟨?_, (image_inclusion_iff _).2 ?_, fun h ↦ ?_⟩
  · intro h
    have h' := congrArg ULift.down h
    change (1 : WithTop ℕ) = 2 at h'
    exact (by decide : (1 : WithTop ℕ) ≠ 2) h'
  · rw [isLimitDiagram_nerve_iff, limitCone, cone_base, cone_apex]
    constructor
    · rintro _ ⟨k, rfl⟩
      exact one_le_values k
    · intro a ha
      exact ha ⟨nerveEquiv.symm ⟨0⟩, rfl⟩
  · have hglb := (isLimitDiagram_nerve_iff _).1 ((image_inclusion_iff _).1 h)
    rw [zeroCone, cone_base, cone_apex] at hglb
    have hle := hglb.2 (show ULift.up (1 : WithTop ℕ) ∈ lowerBounds
      (Set.range (posetNerveEval diagram)) from by rintro _ ⟨k, rfl⟩; exact one_le_values k)
    exact (by decide : ¬ (1 : WithTop ℕ) ≤ 0) hle

/-- The literal inclusion for the countable shape is an accessible functor. -/
theorem accessible_inclusion : AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} D.ι := by
  have hC : IsIndAccessible.{0} C :=
    ((isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (WithTop ℕ)).2
      fun s ↦ ⟨sSup s, isLUB_sSup s⟩).1
  exact (hC.limitConeSubcategory (K := K) (fun p ↦
    (exists_isLimitDiagram_nerve_iff_isGLB p).2 ⟨sInf _, isGLB_sInf _⟩)).2

end

end HigherToposTheory.Examples.LimitConeAccessibility
