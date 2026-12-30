module

import HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint

/-!
# Examples for free cocompletions of large ∞-categories (HTT Corollary 5.3.6.10)

Concrete instances of `HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint`:

1. The nerve of the large category `Type u` is a quasicategory in `SSet.{u + 1}` (its objects form
   a proper class relative to `u`). Its free cocompletion under `u`-small colimits, preserving no
   colimits (`𝒦 = ⊥`), exists in `SSet.{u + 1}`, the universe of `nerve (Type u)`.
2. The same holds relative to all `u`-small colimit diagrams of `nerve (Type u)`
   (`𝒦 = 𝒦'` the class of degreewise `u`-small simplicial sets).
3. HTT Corollary 5.3.6.10 for `⊥ ≤ smallSSet`: the inclusion of the large ∞-categories with
   `u`-small colimits into all large ∞-categories has a left adjoint, with no free-cocompletion
   hypothesis.
4. HTT Corollary 5.3.6.10 for a class of shapes that are not `u`-small: the simplicial sets
   isomorphic to the discrete simplicial set on a type of cardinality `univ.{u, u + 1}`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint

namespace LargeCocompletionInclusionAdjointExamples

universe u

/-- The degreewise `u`-small simplicial sets in `SSet.{u + 1}`: the small shapes of colimits. -/
abbrev smallSSet : ObjectProperty SSet.{u + 1} := fun K ↦ FunctorToTypes.Small.{u} K

/-- The nerve of `Type u` has a same-universe free cocompletion under `u`-small colimits. -/
example : ∃ (P : SSet.{u + 1}) (j : nerve (Type u) ⟶ P),
    IsFreeCocompletion smallSSet.{u}
      (colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{u + 1}) (nerve (Type u))) j :=
  exists_isFreeCocompletion_colimitDiagramsIndexedBy_of_small bot_le (fun _ h ↦ h) _

/-- The free cocompletion of `nerve (Type u)` preserving its `u`-small colimits. -/
example : ∃ (P : SSet.{u + 1}) (j : nerve (Type u) ⟶ P),
    IsFreeCocompletion smallSSet.{u}
      (colimitDiagramsIndexedBy smallSSet.{u} (nerve (Type u))) j :=
  exists_isFreeCocompletion_colimitDiagramsIndexedBy_of_small le_rfl (fun _ h ↦ h) _

/-- HTT Corollary 5.3.6.10 for `⊥ ≤ smallSSet`, unconditionally. -/
example : ∃ L : catInfinityColimit (⊥ : ObjectProperty SSet.{u + 1}) ⟶
      catInfinityColimit smallSSet.{u},
    IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion bot_le) :=
  (exists_leftAdjoint_catInfinityColimitInclusion_of_small bot_le fun _ h ↦ h).imp
    fun _ h ↦ h.1

/-- The discrete simplicial set on a type of cardinality `univ.{u, u + 1}`. It has `univ.{u, u + 1}`
vertices, so it is not `u`-small. -/
abbrev largeDiscrete : SSet.{u + 1} := nerve (Discrete (Cardinal.univ.{u, u + 1}).out)

/-- HTT Corollary 5.3.6.10 for the class of simplicial sets isomorphic to `largeDiscrete`, with the
bound `succ (⨆ n, #(largeDiscrete _⦋n⦌))`. -/
example : ∃ L : catInfinityColimit (⊥ : ObjectProperty SSet.{u + 1}) ⟶
      catInfinityColimit (fun K : SSet.{u + 1} ↦ Nonempty (K ≅ largeDiscrete.{u})),
    IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion bot_le) := by
  let c : SimplexCategoryᵒᵖ → Cardinal.{u + 1} := fun n ↦ Cardinal.mk (largeDiscrete.{u}.obj n)
  have hc : BddAbove (Set.range c) := Cardinal.bddAbove_of_small
  refine (exists_leftAdjoint_catInfinityColimitInclusion_of_bounded bot_le
    ⟨Order.succ (⨆ n, c n), ?_⟩).imp fun _ h ↦ h.1
  rintro K ⟨e⟩ n
  refine (hasCardinalLT_iff_of_equiv (e.app n).toEquiv _).2 ?_
  simp only [HasCardinalLT, Cardinal.lift_id]
  exact Order.lt_succ_of_le (le_ciSup hc n)

end LargeCocompletionInclusionAdjointExamples
