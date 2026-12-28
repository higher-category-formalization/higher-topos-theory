module

public import HigherToposTheory.Chapter7.WielandFiniteGEMInduction
import HigherToposTheory.Chapter7.WielandSingleGEMBinary

/-!
# Binary tests on nontrivial subfamilies

For HTT Warning 7.2.2.31, the singleton case of the finite product induction
needs no splitting hypothesis because its only projection has a left inverse
on the whole product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open FiniteGEM

/-- Test binary splitting only on finite subfamilies with at least two coordinates. -/
@[expose] def ProperSplits {ι : Type} (e : ι → ℕ) : Prop :=
  ∀ (α : Type) [Finite α] (f : α ↪ ι), Nontrivial α → ∃ i, Binary (fun j => e (f j)) i

/-- Singleton subfamilies split automatically at their unique coordinate. -/
theorem splits_iff {ι : Type} (e : ι → ℕ) : Splits e ↔ ProperSplits e := by
  constructor
  · intro h α _ f _
    exact h α f inferInstance
  · intro h α _ f ha
    rcases subsingleton_or_nontrivial α with hs | ht
    · obtain ⟨i⟩ := ha
      exact ⟨i, binary_single _ i⟩
    · exact h α f ht

/-- A subsingleton family has no nontrivial subfamily to test. -/
theorem proper_single {ι : Type} [Subsingleton ι] (e : ι → ℕ) : ProperSplits e := by
  intro α _ f _
  exact (not_nontrivial ι f.injective.nontrivial).elim

end HigherToposTheory.WielandTower.SingleGEM
