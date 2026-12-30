module

public import HigherToposTheory.Chapter5.TruncationLeftExactComparison
public import HigherToposTheory.Chapter5.TruncationReflectionComparison
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

/-!
# Truncation commutes with left exact colimit-preserving functors of presentable ∞-categories

[HTT Proposition 5.5.6.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=518), April 2017,
printed p. 500. Let `C` and `D` be presentable ∞-categories and let `F : C ⟶ D` be a left exact
functor which preserves small colimits. Then `τ≤k^D ∘ F ≃ τ≤k F ∘ τ≤k^C`.

`IsLeftExact.areHomotopic_truncation_comp` states the comparison for a functor with a given right
adjoint. This file removes that hypothesis for presentable ∞-categories, and states the result in
the same form, for any `k`-truncation reflections with `k ≥ -2`. The proof is the comparison
`TruncationReflectionComparison.exists_comparison_of_reflections`: `F` carries the generating
spherical folds of `τ≤k^C` to spherical folds of `D`, so it sends `τ≤k^C`-equivalences to
`τ≤k^D`-equivalences.

## Main results

- `IsPresentableQuasicategory.admitsFiniteColimits_op_max`: a presentable ∞-category in any
  universe above `u + 1` admits finite limits.
- `IsLeftExact.areHomotopic_truncation_comp_of_isPresentable`: HTT Proposition 5.5.6.28 for
  presentable ∞-categories and any `k`-truncation reflections.
- `IsLeftExact.areHomotopic_truncation_comp_ι_of_isPresentable`: the same comparison after the
  inclusion `τ≤k D ⊆ D`.
- `IsLeftExact.exists_truncation_comp_of_isPresentable`: the `k`-truncation reflections exist
  (HTT Proposition 5.5.6.18) and satisfy the comparison.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial

universe u w

namespace HigherToposTheory

/-- A presentable ∞-category admits finite limits (part of HTT Corollary 5.5.2.4), for a
simplicial set in any universe above `u + 1`. This generalizes
`IsPresentableQuasicategory.admitsFiniteColimits_op`, which is stated in universe `u + 1`. -/
theorem IsPresentableQuasicategory.admitsFiniteColimits_op_max {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    AdmitsFiniteColimits C.op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  obtain ⟨q, hq, hlim⟩ := hC.exists_limitDiagram p
  exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hlim)⟩

/-- A cylinder which is an equivalence in the functor ∞-category exhibits homotopic maps. -/
private theorem areHomotopic_of_isEquivalenceCylinder {A D : SSet.{u}} [D.Quasicategory]
    {f g : A ⟶ D} (H : SSet.Homotopy f g) (hH : IsEquivalenceCylinder H.h) : AreHomotopic f g :=
  SliceClassification.areHomotopic_of_homotopy H fun x ↦
    isIso_homMk_of_edge_eq _ _
      (by rw [Edge.mk'_edge, cylinderEdge, ← SliceClassification.homEdge_yoneda,
        Equiv.apply_symm_apply])
      ((isEquivalenceCylinder_iff H.h).1 hH x)

variable {C D : SSet.{max (u + 1) w}} [C.Quasicategory] [D.Quasicategory]

/-- **HTT Proposition 5.5.6.28.** Let `C` and `D` be presentable ∞-categories and let
`F : C ⟶ D` be a left exact functor which preserves small colimits. Let `RC : C ⟶ τ≤k C` and
`RD : D ⟶ τ≤k D` be left adjoint to the inclusions, for some `k ≥ -2`. Then `RD ∘ F` is
equivalent to `τ≤k F ∘ RC`, where `τ≤k F : τ≤k C ⟶ τ≤k D` is the restriction of `F`. -/
theorem IsLeftExact.areHomotopic_truncation_comp_of_isPresentable
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D) {F : C ⟶ D} (hF : IsLeftExact F)
    (hc : PreservesSmallColimits.{u} F) {k : ℤ} (hk : -2 ≤ k)
    {RC : C ⟶ (truncatedObjects k C : SSet.{max (u + 1) w})}
    {RD : D ⟶ (truncatedObjects k D : SSet.{max (u + 1) w})}
    (hRC : IsQuasicategoryLeftAdjoint RC (truncatedObjects k C).ι)
    (hRD : IsQuasicategoryLeftAdjoint RD (truncatedObjects k D).ι) :
    AreHomotopic (F ≫ RD)
      (RC ≫ truncatedObjectsMap F k
        (hF.preservesTruncatedObjects hC.admitsFiniteColimits_op_max k)) := by
  let : (truncatedObjects k D : SSet.{max (u + 1) w}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨ηC, hηC⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hRC
  obtain ⟨ηD, hηD⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hRD
  obtain ⟨fn, hfn, e, he, -⟩ := TruncationReflectionComparison.exists_comparison_of_reflections hk
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC)
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory D).1 hD) hF hc ηC hηC ηD hηD
  obtain ⟨H, hH, -⟩ := TruncationReflectionComparison.comparison_in_truncated_target hfn e he
  have hfn' : fn = truncatedObjectsMap F k
      (hF.preservesTruncatedObjects hC.admitsFiniteColimits_op_max k) :=
    (cancel_mono (truncatedObjects k D).ι).1 (hfn.trans (truncatedObjectsMap_ι _ _ _).symm)
  rw [← hfn']
  exact areHomotopic_of_isEquivalenceCylinder H hH

/-- **HTT Proposition 5.5.6.28** in the ambient target. Under the hypotheses of
`IsLeftExact.areHomotopic_truncation_comp_of_isPresentable`, `ι ∘ RD ∘ F` is equivalent to
`F ∘ ι ∘ RC`. -/
theorem IsLeftExact.areHomotopic_truncation_comp_ι_of_isPresentable
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D) {F : C ⟶ D} (hF : IsLeftExact F)
    (hc : PreservesSmallColimits.{u} F) {k : ℤ} (hk : -2 ≤ k)
    {RC : C ⟶ (truncatedObjects k C : SSet.{max (u + 1) w})}
    {RD : D ⟶ (truncatedObjects k D : SSet.{max (u + 1) w})}
    (hRC : IsQuasicategoryLeftAdjoint RC (truncatedObjects k C).ι)
    (hRD : IsQuasicategoryLeftAdjoint RD (truncatedObjects k D).ι) :
    AreHomotopic (F ≫ RD ≫ (truncatedObjects k D).ι) (RC ≫ (truncatedObjects k C).ι ≫ F) := by
  have h := (hF.areHomotopic_truncation_comp_of_isPresentable hC hD hc hk hRC hRD).comp_right
    (truncatedObjects k D).ι
  simpa only [Category.assoc, truncatedObjectsMap_ι] using h

/-- **HTT Proposition 5.5.6.28**, with the truncation reflections supplied by HTT Proposition
5.5.6.18. For presentable `C` and `D`, a left exact functor `F : C ⟶ D` which preserves small
colimits, and `k ≥ -2`, there are `k`-truncation reflections `RC` and `RD`, and for these
`RD ∘ F ≃ τ≤k F ∘ RC`. -/
theorem IsLeftExact.exists_truncation_comp_of_isPresentable
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D) {F : C ⟶ D} (hF : IsLeftExact F)
    (hc : PreservesSmallColimits.{u} F) {k : ℤ} (hk : -2 ≤ k) :
    ∃ (RC : C ⟶ (truncatedObjects k C : SSet.{max (u + 1) w}))
      (RD : D ⟶ (truncatedObjects k D : SSet.{max (u + 1) w})),
      IsQuasicategoryLeftAdjoint RC (truncatedObjects k C).ι ∧
      IsQuasicategoryLeftAdjoint RD (truncatedObjects k D).ι ∧
      AreHomotopic (F ≫ RD)
        (RC ≫ truncatedObjectsMap F k
          (hF.preservesTruncatedObjects hC.admitsFiniteColimits_op_max k)) := by
  obtain ⟨-, RC, hRC, -⟩ := TruncationReflection.exists_accessibleTruncationReflection hk
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC)
  obtain ⟨-, RD, hRD, -⟩ := TruncationReflection.exists_accessibleTruncationReflection hk
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory D).1 hD)
  exact ⟨RC, RD, hRC, hRD, hF.areHomotopic_truncation_comp_of_isPresentable hC hD hc hk hRC hRD⟩

end HigherToposTheory
