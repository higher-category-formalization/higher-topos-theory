module

import HigherToposTheory.Chapter6.TruncatedHomotopyDetection
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all Examples.ConnectiveMorphisms
import all Examples.InfinityToposTruncationConnectivity
import all Examples.SpacesEffectiveEpimorphisms
import all Examples.SphereHomotopyGroups

/-!
# Examples for HTT Remark 6.5.1.8 (Detecting truncated morphisms by homotopy groups)

We exhibit four discriminating witnesses instantiating `TruncatedHomotopyDetection`:

1. **Positive non-trivial witness (`B(ℤ/2) ⟶ pt` in `spaces.{0}`):** This morphism is `1`-truncated
   (hence `3`-truncated) and not `0`-truncated. Starting from the coarse bound `3`, downward
   induction detects `1`-truncatedness from the vanishing of `π_k` for `k > 1`, and detects
   failure of `0`-truncatedness via non-triviality of `π_1`.
2. **Positive discrete witness (`discBool ⟶ pt` in `spaces.{0}`):** Starting from the bound `2`,
   downward induction detects `0`-truncatedness from the vanishing of `π_k` for `k ≥ 1`, while
   failure of `(-1)`-truncatedness reflects non-triviality of `π_0`.
3. **Lower-endpoint control (`m = -2`, hypercomplete and bounded):** In `spaces.{0}`, the inclusion
   of a point into the discrete two-point space is `(-1)`-truncated with all `π_k` (`k ≥ 0`)
   trivial, yet is neither an effective epimorphism nor an equivalence.
4. **Non-hypercomplete witness (HTT Remark 6.5.1.8, second sentence):** In `Shv(PseudoSphere)`,
   there is an `∞`-connective morphism (effective epimorphism with all `π_k` trivial for `k ≥ 0`)
   that is not `m`-truncated for any `m : ℤ`, showing that bounded truncation cannot be dropped.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.InfinityToposTruncationConnectivity
open HigherToposTheory.Examples.SphereHomotopyGroups
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncatedHomotopyDetection

/-- For `B(ℤ/2) ⟶ pt` in `spaces.{0}`, starting from the coarse bound `3`-truncated, vanishing of
`π_k` for `k > 1` detects `1`-truncatedness, while `π_1` is non-trivial because `B(ℤ/2) ⟶ pt` is
not `0`-truncated. -/
example :
    IsTruncatedMorphism 3 (spacesEdge (toPt B2)) ∧
    (∀ k : ℕ, (1 : ℤ) < (k : ℤ) →
      HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge (toPt B2))) k) ∧
    IsTruncatedMorphism 1 (spacesEdge (toPt B2)) ∧
    ¬ HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge (toPt B2))) 1 := by
  have h₁ : IsTruncatedMorphism 1 (spacesEdge (toPt B2)) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by norm_num)) _).1
        isTruncatedObject_one_b2
  have h₃ : IsTruncatedMorphism 3 (spacesEdge (toPt B2)) := h₁.mono (by norm_num)
  have hπ : ∀ k : ℕ, (1 : ℤ) < (k : ℤ) →
      HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge (toPt B2))) k :=
    (spacesTopos.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup h₃ (by norm_num)).1 h₁
  have h₁_detected : IsTruncatedMorphism 1 (spacesEdge (toPt B2)) :=
    (spacesTopos.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup h₃ (by norm_num)).2 hπ
  have hnot1 : ¬ HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge (toPt B2))) 1 := by
    intro htriv1
    have h₀ : IsTruncatedMorphism 0 (spacesEdge (toPt B2)) :=
      (spacesTopos.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup h₃ (by norm_num)).2
        fun k hk ↦ by
          rcases eq_or_lt_of_le (show (1 : ℤ) ≤ (k : ℤ) by omega) with h1 | hgt1
          · exact (show k = 1 by omega) ▸ htriv1
          · exact hπ k hgt1
    exact not_isTruncatedObject_zero_b2
      ((isTruncatedObject_source_iff_isTruncatedMorphism
        (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by norm_num)) _).2 h₀)
  exact ⟨h₃, hπ, h₁_detected, hnot1⟩

/-- For `discBool ⟶ pt` in `spaces.{0}`, starting from the bound `2`-truncated, vanishing of
`π_k` for `k > 0` detects `0`-truncatedness, while `π_0` is non-trivial because `discBool ⟶ pt` is
an effective epimorphism that is not an equivalence (hence not `(-1)`-truncated). -/
example :
    IsTruncatedMorphism 2 (spacesEdge (toPt discBool)) ∧
    (∀ k : ℕ, (0 : ℤ) < (k : ℤ) →
      HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge (toPt discBool))) k) ∧
    IsTruncatedMorphism 0 (spacesEdge (toPt discBool)) ∧
    ¬ HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge (toPt discBool))) 0 := by
  have h₀ : IsTruncatedMorphism 0 (spacesEdge (toPt discBool)) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by norm_num)) _).1
        (isTruncatedObject_ofKan_discreteKan Bool)
  have h₂ : IsTruncatedMorphism 2 (spacesEdge (toPt discBool)) := h₀.mono (by norm_num)
  have hπ : ∀ k : ℕ, (0 : ℤ) < (k : ℤ) →
      HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge (toPt discBool))) k :=
    (spacesTopos.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup h₂ (by norm_num)).1 h₀
  have h₀_detected : IsTruncatedMorphism 0 (spacesEdge (toPt discBool)) :=
    (spacesTopos.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup h₂ (by norm_num)).2 hπ
  have hnot0 : ¬ HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge (toPt discBool))) 0 := by
    intro htriv0
    have hepi : IsEffectiveEpimorphism (spacesEdge (toPt discBool)) :=
      (isNConnective_zero_iff _).1 isNConnective_zero_toPt_discBool
    have hneg2 : IsTruncatedMorphism (-2) (spacesEdge (toPt discBool)) :=
      (spacesTopos.isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall h₂).2
        ⟨hepi, fun k ↦ by
          cases k with
          | zero => exact htriv0
          | succ k => exact hπ (k + 1) (by omega)⟩
    exact not_isIso_toPt_discBool ((isTruncatedMorphism_neg_two_iff_isIso _).1 hneg2)
  exact ⟨h₂, hπ, h₀_detected, hnot0⟩

/-- **Lower-endpoint control (`m = -2`).** In `spaces.{0}`, a `(-1)`-truncated morphism whose
relative homotopy groups `π_k` all vanish for `k : ℕ` need not be `(-2)`-truncated without
effective epimorphy. -/
example :
    ∃ (x y : spaces.{0} _⦋0⦌) (f : Edge x y),
      IsTruncatedMorphism (-1) f ∧
      (∀ k : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) k) ∧
      ¬ IsEffectiveEpimorphism f ∧
      ¬ IsTruncatedMorphism (-2) f := by
  obtain ⟨x, y, f, hmono, hπ, -, hnotEpi, hnotNeg2⟩ :=
    exists_truncatedMorphism_spaces_trivialHomotopyGroups_not_equiv.{0}
  exact ⟨x, y, f, hmono, hπ, hnotEpi, hnotNeg2⟩

/-- **Non-hypercomplete witness (HTT Remark 6.5.1.8, second sentence).** In `Shv(PseudoSphere)`,
there exists an `∞`-connective morphism whose relative homotopy groups `π_k` all vanish (and
every sphere-defined representative is final), yet it is not `n`-truncated for any `n : ℤ`. -/
example :
    ∃ (x y : (sheavesOfSpace (ULift.{1} (ULift.{0} PseudoSphere)) spaces.{0} : SSet.{1}) _⦋0⦌)
      (f : Edge x y),
      IsNConnective (⊤ : WithBot (WithTop ℕ)) f ∧
      (∀ k : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) k) ∧
      (∀ n : ℤ, ¬ IsTruncatedMorphism n f) := by
  obtain ⟨x, y, f, hconn, hπ, -, hnotTrunc⟩ :=
    exists_infinityConnective_not_isTruncatedMorphism_sheavesOfSpace_pseudoSphere.{0}
  exact ⟨x, y, f, hconn, hπ, hnotTrunc⟩

end HigherToposTheory.Examples.TruncatedHomotopyDetection
