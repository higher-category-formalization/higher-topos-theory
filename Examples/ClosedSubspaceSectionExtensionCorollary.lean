module

import HigherToposTheory.Chapter7.ClosedSubspaceSectionExtensionCorollary
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all Examples.SheafStalks
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Moving example for unconditional closed-subspace section extension (HTT Corollary 7.1.5.5)

Over the noncompact paracompact Hausdorff real line `ℝ`, consider the nonconstant skyscraper sheaf
`skyscraper` at `0` with values in `Bool` and the moving family of closed intervals
`[s, s + 1] ⊆ ℝ` (`s : ℝ`).

Using the unconditional HTT Corollary 7.1.5.5 (`exists_open_section_samePathComponent_sheafPullback`),
we verify:
- for every `s : ℝ` (whether `0 ∈ [s, s + 1]` or `0 ∉ [s, s + 1]`), every global section `η₀` of
  the sheaf pullback `i_s^* skyscraper` extends up to path component to a section of `skyscraper`
  over an open neighbourhood `U ⊇ [s, s + 1]`;
- at `s = -1 / 2` (containing `0`), the two distinct global sections `true` and `false` of
  `skyscraper` (witnessing that `skyscraper` is non-final) induce sections of `i^* skyscraper`
  which both lift to open neighbourhoods of `[-1 / 2, 1 / 2]`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SheafStalks
open scoped Simplicial

namespace HigherToposTheory.Examples.ClosedSubspaceSectionExtensionCorollary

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

/-- **Unconditional section extension along all moving closed intervals (HTT Corollary 7.1.5.5)**:
for every `s : ℝ`, every global section `η₀` of `i_s^* skyscraper` on `[s, s + 1]` extends up to
path component to a section of `skyscraper` on some open neighbourhood `U ⊇ [s, s + 1]`. -/
theorem exists_open_section_movingClosedInterval (s : ℝ)
    (η₀ : (sheafSections ((sheafPullback
      (uliftContinuousMap.{0, 1}
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(TopCat.of (movingClosedInterval s), TopCat.of ℝ)))).app (op ⦋0⦌) skyscraper) ⊤) _⦋0⦌) :
    let i := uliftContinuousMap.{0, 1}
      (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of (movingClosedInterval s), TopCat.of ℝ))
    ∃ (U : Opens Line)
      (hpre : preimageOpens i U = ⊤)
      (η : (sheafSections skyscraper U) _⦋0⦌),
      π₀.mk ((eqToHom (by
        rw [sheafSections, sheafValue_sheafDirectImage, hpre]) :
          sheafSections ((sheafDirectImage i spaces.{0}).app (op ⦋0⦌)
              ((sheafPullback i).app (op ⦋0⦌) skyscraper)) U ⟶
            sheafSections ((sheafPullback i).app (op ⦋0⦌) skyscraper) ⊤).app (op ⦋0⦌)
        ((spacesHom (sheafValueMap (sheafPullbackUnitEdge i skyscraper) U)).hom.app (op ⦋0⦌) η)) =
      π₀.mk η₀ :=
  exists_open_section_samePathComponent_sheafPullback
    (X := TopCat.of ℝ) (isClosed_movingClosedInterval s) skyscraper η₀

/-- The two distinct global sections of `skyscraper` (`true` and `false` at `0`) witness that
`skyscraper` is non-final, and their images in `i^* skyscraper` on `[-1 / 2, 1 / 2]` (which
contains `0`) both lift to open neighbourhoods via HTT Corollary 7.1.5.5. -/
theorem exists_nonFinal_and_two_pulledBack_sections :
    let Y := movingClosedInterval (-1 / 2)
    let i := uliftContinuousMap.{0, 1}
      (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, TopCat.of ℝ))
    (∃ (t : (sheavesOfSpace Line spaces.{0} : SSet.{1}) _⦋0⦌) (_ : IsFinal _ t)
      (f : Edge skyscraper t), ¬ IsIso (homMk f)) ∧
    ∀ b : Bool,
      let σ : (sheafSections skyscraper ⊤) _⦋0⦌ :=
        (π₀.mk_surjective ((skyscraperSectionsEquiv (ULift.up 0 : Line) Bool ⊤).symm
          fun _ ↦ b)).choose
      let η₀ : (sheafSections ((sheafPullback i).app (op ⦋0⦌) skyscraper) ⊤) _⦋0⦌ :=
        (eqToHom (by
          have htop : preimageOpens i ⊤ = ⊤ := Opens.ext rfl
          rw [sheafSections, sheafValue_sheafDirectImage, htop]) :
            sheafSections ((sheafDirectImage i spaces.{0}).app (op ⦋0⦌)
                ((sheafPullback i).app (op ⦋0⦌) skyscraper)) ⊤ ⟶
              sheafSections ((sheafPullback i).app (op ⦋0⦌) skyscraper) ⊤).app (op ⦋0⦌)
          ((spacesHom (sheafValueMap (sheafPullbackUnitEdge i skyscraper) ⊤)).hom.app (op ⦋0⦌) σ)
      ∃ (U : Opens Line) (hpre : preimageOpens i U = ⊤) (η : (sheafSections skyscraper U) _⦋0⦌),
        π₀.mk ((eqToHom (by
          rw [sheafSections, sheafValue_sheafDirectImage, hpre]) :
            sheafSections ((sheafDirectImage i spaces.{0}).app (op ⦋0⦌)
                ((sheafPullback i).app (op ⦋0⦌) skyscraper)) U ⟶
              sheafSections ((sheafPullback i).app (op ⦋0⦌) skyscraper) ⊤).app (op ⦋0⦌)
          ((spacesHom (sheafValueMap (sheafPullbackUnitEdge i skyscraper) U)).hom.app (op ⦋0⦌) η)) =
        π₀.mk η₀ := by
  refine ⟨?_, fun _ ↦ exists_open_section_movingClosedInterval (-1 / 2) _⟩
  obtain ⟨t, ht, f, -, -, hnot⟩ := HigherToposTheory.Examples.SheafStalks.exists_edge
  exact ⟨t, ht, f, hnot⟩

end HigherToposTheory.Examples.ClosedSubspaceSectionExtensionCorollary
