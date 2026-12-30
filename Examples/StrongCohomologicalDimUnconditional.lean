module

import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.StrongCohomologicalDimUnconditional

/-!
# Witnesses for the comparisons of HTT Remark 7.2.2.19 without the gerbe obstruction hypothesis

1. On `spaces.{0}` the right-hand sides of the comparisons at `n = 0` and `n = 2` hold, and the
   condition of Theorem 7.2.2.29 follows at `n = 2` from cohomological dimension `≤ 2` alone. No
   separate proof of `GerbeObstructionClasses` for spaces is used.
2. The slice `spaces.{0}_{/B A₅}` is a negative witness for the `0`-gerbe clause of the `n = 0`
   comparison. The universal `A₅`-torsor is a `0`-gerbe without a global section, so that clause
   fails, the conjunction on the right-hand side fails, and the condition of Theorem 7.2.2.29
   fails at `n = 0`. This does not show that the `0`-gerbe clause is independent of the
   cohomological dimension clause, which quantifies over all coefficient objects and is not
   proved to hold or to fail on this slice, and it says nothing about the `1`-gerbe clause.
-/

open CategoryTheory MonoidalCategory SSet
open HigherToposTheory
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.StrongCohomologicalDimBridge
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.StrongCohomologicalDimUnconditional

noncomputable section

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

/-! ### Spaces -/

private instance : Limits.HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
  isInfinityTopos_spaces.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory

private abbrev ptObj : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}

private theorem isFinal_ptObj : IsFinal spaces.{0} ptObj :=
  isFinal_onePointSpace.{0}

private theorem hasStrongCohomologicalDimLE_zero_spaces :
    HasStrongCohomologicalDimLE spaces.{0} ptObj 0 :=
  hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE isFinal_ptObj
    (hasHomotopyDimensionLE_zero_spaces isFinal_ptObj)

/-- The three clauses of the `n = 0` comparison hold on spaces. -/
example :
    (∀ x : spaces.{0} _⦋0⦌, IsGerbe 0 x → Nonempty (Edge ptObj x)) ∧
      (∀ x : spaces.{0} _⦋0⦌, IsGerbe 1 x → Nonempty (Edge ptObj x)) ∧
      HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj
        ((0 : ℕ) : WithBot ℕ) :=
  (hasStrongCohomologicalDimLE_zero_iff_unconditional isInfinityTopos_spaces isFinal_ptObj).1
    hasStrongCohomologicalDimLE_zero_spaces

/-- On spaces, cohomological dimension `≤ 2` gives a global section of every `2`-connective
truncated object. -/
example : HasTruncatedSectionProperty spaces.{0} ptObj 2 := by
  have hAb : HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj
      ((2 : ℕ) : WithBot ℕ) :=
    hasAbelianCohomologicalDimensionLE_of_hasStrongCohomologicalDimLE isInfinityTopos_spaces
      isFinal_ptObj (hasStrongCohomologicalDimLE_zero_spaces.mono (Nat.zero_le 2))
  exact (hasTruncatedSectionProperty_iff_hasAbelianCohomologicalDimensionLE
    isInfinityTopos_spaces isFinal_ptObj le_rfl).2 hAb

/-! ### The slice over `B A₅` -/

private abbrev A5 : Type := alternatingGroup (Fin 5)

private abbrev sliceBA5 : SSet.{1} :=
  simplicialOvercategory (SSet.const (classifyingSpace A5) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})

private abbrev sliceFinal : sliceBA5 _⦋0⦌ :=
  overcategoryVertex (Edge.id (classifyingSpace A5))

private theorem isInfinityTopos_sliceBA5 : IsInfinityTopos.{0, 1} sliceBA5 :=
  isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces (classifyingSpace A5)

private instance : Limits.HasFiniteProducts (discreteObjectsCategory sliceBA5) :=
  isInfinityTopos_sliceBA5.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory

/-- In `spaces_{/B A₅}` the `0`-gerbe clause of the `n = 0` comparison fails, so the conjunction
on its right-hand side fails and some `0`-connective truncated object has no global section. The
other two clauses are not decided here. -/
example :
    ¬ (∀ x : sliceBA5 _⦋0⦌, IsGerbe 0 x → Nonempty (Edge sliceFinal x)) ∧
      ¬ ((∀ x : sliceBA5 _⦋0⦌, IsGerbe 0 x → Nonempty (Edge sliceFinal x)) ∧
        (∀ x : sliceBA5 _⦋0⦌, IsGerbe 1 x → Nonempty (Edge sliceFinal x)) ∧
        HasAbelianCohomologicalDimensionLE sliceBA5 isInfinityTopos_sliceBA5 sliceFinal
          ((0 : ℕ) : WithBot ℕ)) ∧
      ¬ HasTruncatedSectionProperty sliceBA5 sliceFinal 0 := by
  have hFinal : IsFinal sliceBA5 sliceFinal := isFinal_overcategoryVertex_id (classifyingSpace A5)
  have h0 : ¬ (∀ x : sliceBA5 _⦋0⦌, IsGerbe 0 x → Nonempty (Edge sliceFinal x)) := fun h ↦
    not_nonempty_edge_overcategoryVertex_alternatingFiveBasepoint
      (h _ (isGerbe_zero_overcategoryVertex_classifyingSpaceBasepoint A5))
  exact ⟨h0, fun h ↦ h0 h.1, fun h ↦ h0
    ((hasTruncatedSectionProperty_zero_iff isInfinityTopos_sliceBA5 hFinal).1 h).1⟩

end

end HigherToposTheory.Examples.StrongCohomologicalDimUnconditional
