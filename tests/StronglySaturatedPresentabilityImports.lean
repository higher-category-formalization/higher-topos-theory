module

import HigherToposTheory.Chapter5.StronglySaturatedPresentability

/-! Import and public API test for `HigherToposTheory.Chapter5.StronglySaturatedPresentability`
(HTT Lemma 5.5.4.14). -/

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.LocalEquivalences
open scoped Simplicial

universe u w

/-- Multi-step derivation 1: On a presentable quasicategory `C`, the strongly saturated closure of
any `u`-small generating set `T` cuts out a presentable arrow subcomplex containing every arrow
object isomorphic in `Fun(Δ[1], C)` to a generator in `T`. -/
example {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hInit : HasInitialObject C)
    (T : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)) [Small.{u} T]
    {f : (Δ[1] : SSet.{u + 1}) ⟶ C} (hf : f ∈ T)
    {y : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌}
    (e : SSet.HomotopyCategory.mk (arrowVertex f) ≅ SSet.HomotopyCategory.mk y) :
    IsPresentableQuasicategory.{u, u + 1}
        (saturatedArrowSubcategory (stronglySaturatedClosure.{u + 1, u} T) : SSet.{u + 1}) ∧
      y ∈ (saturatedArrowSubcategory (stronglySaturatedClosure.{u + 1, u} T)).obj (op ⦋0⦌) := by
  have hSat : IsStronglySaturated.{u + 1, u} (stronglySaturatedClosure.{u + 1, u} T) :=
    isStronglySaturated_stronglySaturatedClosure T
  have hGen : IsSmallGeneratedStronglySaturated.{u + 1, u} (stronglySaturatedClosure.{u + 1, u} T) :=
    isSmallGeneratedStronglySaturated_stronglySaturatedClosure T
  have hfMem : edgeOfArrowVertex (arrowVertex f) ∈ stronglySaturatedClosure.{u + 1, u} T := by
    rw [edgeOfArrowVertex_arrowVertex]
    exact subset_stronglySaturatedClosure T hf
  exact ⟨hSat.isPresentable_of_isSmallGenerated hC hGen,
    (mem_saturatedArrowSubcategory_vertex _ y).2 (hSat.mem_of_arrowIso hInit e hfMem)⟩

/-- Multi-step derivation 2: A `u`-small indexed join of strongly saturated classes with accessible
arrow subcomplexes on a presentable quasicategory has a presentable arrow subcomplex. -/
example {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {I : Type w} [Small.{u} I]
    (S : I → Set ((Δ[1] : SSet.{u + 1}) ⟶ C))
    (hS : ∀ i, IsStronglySaturated.{u + 1, u} (S i))
    (hAcc : ∀ i, IsAccessibleQuasicategory.{u, u + 1} (saturatedArrowSubcategory (S i) : SSet.{u + 1})) :
    IsPresentableQuasicategory.{u, u + 1}
      (saturatedArrowSubcategory (stronglySaturatedClosure.{u + 1, u} (⋃ i, S i)) : SSet.{u + 1}) := by
  have hEx : ∀ i, ∃ T : Set ((Δ[1] : SSet.{u + 1}) ⟶ C),
      Small.{u} T ∧ T ⊆ S i ∧ stronglySaturatedClosure.{u + 1, u} T = S i :=
    fun i ↦ (hS i).isSmallGenerated_of_isAccessible hC.2 (hAcc i)
  choose T hSmallT hTSub hTClosure using hEx
  let : ∀ i, Small.{u} (T i) := hSmallT
  let U : Set ((Δ[1] : SSet.{u + 1}) ⟶ C) := ⋃ i, T i
  have : Small.{u} U := small_iUnion T
  have hClosureEq :
      stronglySaturatedClosure.{u + 1, u} U = stronglySaturatedClosure.{u + 1, u} (⋃ i, S i) := by
    apply Set.Subset.antisymm
    · refine (stronglySaturatedClosure_subset_iff
        (isStronglySaturated_stronglySaturatedClosure (⋃ i, S i))).2 ?_
      exact Set.iUnion_mono hTSub |>.trans (subset_stronglySaturatedClosure (⋃ i, S i))
    · refine (stronglySaturatedClosure_subset_iff
        (isStronglySaturated_stronglySaturatedClosure U)).2 ?_
      refine Set.iUnion_subset fun i ↦ ?_
      rw [← hTClosure i]
      exact (stronglySaturatedClosure_subset_iff
        (isStronglySaturated_stronglySaturatedClosure U)).2
        ((Set.subset_iUnion T i).trans (subset_stronglySaturatedClosure U))
  have hJoinSat : IsStronglySaturated.{u + 1, u} (stronglySaturatedClosure.{u + 1, u} (⋃ i, S i)) :=
    isStronglySaturated_stronglySaturatedClosure _
  have hJoinGen :
      IsSmallGeneratedStronglySaturated.{u + 1, u} (stronglySaturatedClosure.{u + 1, u} (⋃ i, S i)) := by
    rw [← hClosureEq]
    exact isSmallGeneratedStronglySaturated_stronglySaturatedClosure U
  exact ((hJoinSat.isAccessible_isPresentable_isSmallGenerated_tfae hC).out 3 2).1 hJoinGen

example : List Lean.Name := [
  ``HigherToposTheory.saturatedArrowProperty,
  ``HigherToposTheory.saturatedArrowSubcategory,
  ``HigherToposTheory.mem_saturatedArrowSubcategory_vertex,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.mem_of_arrowIso,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.admitsSmallColimits_saturatedArrowSubcategory,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.isPresentable_of_isAccessible,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.isSmallGenerated_of_isAccessible,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.isAccessible_of_isSmallGenerated,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.isPresentable_of_isSmallGenerated,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.isSmallGenerated_of_isPresentable,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.isAccessible_iff_isPresentable,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.isAccessible_iff_isSmallGenerated,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.isPresentable_iff_isSmallGenerated,
  ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.isAccessible_isPresentable_isSmallGenerated_tfae]
