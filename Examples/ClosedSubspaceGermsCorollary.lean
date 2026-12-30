module

import HigherToposTheory.Chapter7.ClosedSubspaceGermsCorollary
import all Examples.SheafStalks
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Moving example for unconditional closed-subspace germs (HTT Corollary 7.1.5.6)

Over the noncompact paracompact Hausdorff real line `ℝ`, consider the nonconstant skyscraper sheaf
`skyscraper` at `0` with values in `Bool` and the moving family of closed intervals
`[s, s + 1] ⊆ ℝ` (`s : ℝ`).

Using the unconditional HTT Corollary 7.1.5.6 (`isGermEquivalence_sheafPullback` and
`isIso_homMk_germEdge_sheafPullback`), we verify:
- for every `s : ℝ`—both when `0 ∈ [s, s + 1]` (e.g. `s = -1 / 2`, where the germs carry the
  nontrivial two-point space `Bool`) and when `0 ∉ [s, s + 1]` (e.g. `s = 1`, where the germs are
  contractible)—the canonical adjunction unit `skyscraper ⟶ i_{s,*} (i_s^* skyscraper)` is an
  equivalence on germs along `[s, s + 1]`, and `germEdge` is an isomorphism in `Ho(spaces)`;
- the germ functor `germFunctor` along every `[s, s + 1]` is left exact;
- `skyscraper` itself is non-final (`¬ IsIso (homMk f)` to the final sheaf).
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SheafStalks
open scoped Simplicial

namespace HigherToposTheory.Examples.ClosedSubspaceGermsCorollary

/-- The closed interval `[s, s + 1]` in `ℝ`. -/
def movingClosedInterval (s : ℝ) : Set ℝ := Set.Icc s (s + 1)

/-- Each moving interval `[s, s + 1]` is closed in `ℝ`. -/
theorem isClosed_movingClosedInterval (s : ℝ) : IsClosed (movingClosedInterval s) :=
  isClosed_Icc

/-- The moving closed intervals are pairwise distinct. -/
theorem movingClosedInterval_injective : Function.Injective movingClosedInterval := by
  intro s s' h
  have hs : s ∈ movingClosedInterval s' := h ▸ ⟨le_rfl, by linarith⟩
  have hs' : s' ∈ movingClosedInterval s := h.symm ▸ ⟨le_rfl, by linarith⟩
  exact le_antisymm hs'.1 hs.1

/-- **Unconditional germ equivalence along all moving closed intervals (HTT Corollary 7.1.5.6)**:
for every `s : ℝ`, the canonical unit `sheafPullbackUnitEdge i_s skyscraper` is an equivalence on
germs along `[s, s + 1]`. -/
theorem isGermEquivalence_sheafPullback_movingClosedInterval (s : ℝ) :
    let i : C(ULift.{1} (movingClosedInterval s), Line) :=
      uliftContinuousMap.{0, 1} ⟨Subtype.val, continuous_subtype_val⟩
    IsGermEquivalence (sheafPullbackUnitEdge i skyscraper)
      (ULift.down ⁻¹' movingClosedInterval s) :=
  isGermEquivalence_sheafPullback (X := ℝ) (isClosed_movingClosedInterval s) skyscraper

/-- The induced germ morphism `colim_{[s, s + 1] ⊆ U} skyscraper(U) ⟶ (i_s^* skyscraper)([s, s + 1])`
is an equivalence in `Ho(spaces)` for every `s : ℝ`. -/
theorem isIso_homMk_germEdge_sheafPullback_movingClosedInterval (s : ℝ) :
    let i : C(ULift.{1} (movingClosedInterval s), Line) :=
      uliftContinuousMap.{0, 1} ⟨Subtype.val, continuous_subtype_val⟩
    IsIso (homMk (germEdge (sheafPullbackUnitEdge i skyscraper)
      (ULift.down ⁻¹' movingClosedInterval s))) :=
  isIso_homMk_germEdge_sheafPullback (X := ℝ) (isClosed_movingClosedInterval s) skyscraper

/-- The germ functor along each moving interval `[s, s + 1]` is left exact. -/
theorem isLeftExact_germFunctor_movingClosedInterval (s : ℝ) :
    IsLeftExact (germFunctor (X := ℝ) (ULift.down ⁻¹' movingClosedInterval s)) :=
  isLeftExact_germFunctor _

/-- Non-vacuous moving witness: `skyscraper` is non-final, yet for every moving interval
`[s, s + 1]` (covering both `0 ∈ [-1 / 2, 1 / 2]` and `0 ∉ [1, 2]`) the canonical pullback unit
is an equivalence on germs in `Ho(spaces)`. -/
theorem exists_nonFinal_and_moving_germEquivalence :
    (∃ (t : (sheavesOfSpace Line spaces.{0} : SSet.{1}) _⦋0⦌) (_ : IsFinal _ t)
      (f : Edge skyscraper t), ¬ IsIso (homMk f)) ∧
    ((0 : ℝ) ∈ movingClosedInterval (-1 / 2)) ∧
    ((0 : ℝ) ∉ movingClosedInterval 1) ∧
    (∀ s : ℝ,
      let i : C(ULift.{1} (movingClosedInterval s), Line) :=
        uliftContinuousMap.{0, 1} ⟨Subtype.val, continuous_subtype_val⟩
      IsIso (homMk (germEdge (sheafPullbackUnitEdge i skyscraper)
        (ULift.down ⁻¹' movingClosedInterval s)))) := by
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ?_,
    isIso_homMk_germEdge_sheafPullback_movingClosedInterval⟩
  · obtain ⟨t, ht, f, -, -, hnot⟩ := HigherToposTheory.Examples.SheafStalks.exists_edge
    exact ⟨t, ht, f, hnot⟩
  · intro h
    linarith [h.1]

end HigherToposTheory.Examples.ClosedSubspaceGermsCorollary
