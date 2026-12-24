module

import HigherToposTheory

/-! Public root import regression test for HTT Remark 6.5.1.8 (`TruncatedHomotopyDetection`). -/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- Positive detection of `m`-truncatedness (`m ≥ -1`) from the root import. -/
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} {n m : ℤ} (hf : IsTruncatedMorphism n f) (hm : -1 ≤ m) :
    IsTruncatedMorphism m f ↔
      ∀ k : ℕ, m < (k : ℤ) → HasTrivialHomotopyGroup (overcategoryVertex f) k :=
  hX.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup hf hm

/-- Lower endpoint (`m = -2`) equivalence detection from the root import. -/
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} {n : ℤ} (hf : IsTruncatedMorphism n f) :
    IsTruncatedMorphism (-2) f ↔ IsNConnective (⊤ : WithBot (WithTop ℕ)) f :=
  hX.isTruncatedMorphism_neg_two_iff_isNConnective_top hf

/-- Non-hypercomplete counterexample from the root import. -/
example :
    ∃ (X : SSet.{u + 1}) (_ : X.Quasicategory), IsInfinityTopos.{u, u + 1} X ∧
      ∃ (x y : X _⦋0⦌) (f : Edge x y),
        IsNConnective (⊤ : WithBot (WithTop ℕ)) f ∧
        (∀ k : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) k) ∧
        (∀ (k : ℕ) (v : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
          {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
          {b : Edge (overcategoryVertex (Edge.id x)) t},
          IsRelativeSphereHomotopyGroup f k v b → IsFinal _ t) ∧
        (∀ n : ℤ, ¬ IsTruncatedMorphism n f) :=
  exists_infinityTopos_infinityConnective_not_isTruncatedMorphism.{u}

example : List Lean.Name := [
  ``HigherToposTheory.hasTrivialHomotopyGroup_of_isTruncatedMorphism,
  ``HigherToposTheory.isTruncatedMorphism_of_forall_hasTrivialHomotopyGroup_le,
  ``HigherToposTheory.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup,
  ``HigherToposTheory.isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall,
  ``HigherToposTheory.isTruncatedMorphism_neg_two_iff_isNConnective_top,
  ``HigherToposTheory.isIso_homMk_iff_isNConnective_top_of_isTruncatedMorphism,
  ``HigherToposTheory.not_isTruncatedMorphism_of_isNConnective_top_of_not_isIso,
  ``HigherToposTheory.IsInfinityTopos.isTruncatedMorphism_of_forall_hasTrivialHomotopyGroup_le,
  ``HigherToposTheory.IsInfinityTopos.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup,
  ``HigherToposTheory.IsInfinityTopos.isTruncatedMorphism_iff_forall_isFinal_of_isRelativeSphereHomotopyGroup,
  ``HigherToposTheory.IsInfinityTopos.isTruncatedMorphism_iff_forall_exists_isRelativeSphereHomotopyGroup_isFinal,
  ``HigherToposTheory.IsInfinityTopos.isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall,
  ``HigherToposTheory.IsInfinityTopos.isTruncatedMorphism_neg_two_iff_isNConnective_top,
  ``HigherToposTheory.IsInfinityTopos.isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall_isFinal,
  ``HigherToposTheory.IsInfinityTopos.not_isTruncatedMorphism_of_isNConnective_top_of_not_isIso,
  ``HigherToposTheory.IsInfinityTopos.exists_infinityConnective_not_isTruncatedMorphism_of_hypercompletion_ne_top,
  ``HigherToposTheory.exists_truncatedMorphism_spaces_trivialHomotopyGroups_not_equiv,
  ``HigherToposTheory.exists_infinityConnective_not_isTruncatedMorphism_sheavesOfSpace_pseudoSphere,
  ``HigherToposTheory.exists_infinityTopos_infinityConnective_not_isTruncatedMorphism]
