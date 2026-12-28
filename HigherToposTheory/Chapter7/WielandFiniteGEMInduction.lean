module

public import HigherToposTheory.Chapter7.WielandFiniteGEMData
public import HigherToposTheory.Chapter7.WielandUnaryGenerated
import HigherToposTheory.Chapter7.WielandFiniteGEMEmpty
import HigherToposTheory.Chapter7.WielandFiniteGEMSplit

/-!
# Binary splittings of finite products

For HTT Warning 7.2.2.31, use embeddings to track the coordinates that remain
after each split. The choice of the next coordinate can depend on the subfamily.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open GEMBasis SeedCup SeedKernel JointTower StartTower

/-- Every nonempty finite subfamily admits generation from one factor and the rest. -/
@[expose] def Splits {ι : Type} (e : ι → ℕ) : Prop :=
  ∀ (α : Type) [Finite α] (f : α ↪ ι), Nonempty α → ∃ i, Binary (fun j => e (f j)) i

/-- Unary generation and successive binary splittings suffice for a finite product. -/
theorem generate_finite {ι : Type} [Finite ι] (e : ι → ℕ) (hb : Splits e)
    (hu : ∀ i k a, UnaryGenerated (e i) k a) : Generates e := by
  suffices h : ∀ (α : Type) [Finite α] (f : α ↪ ι), Generates (fun j => e (f j)) from
    h ι (Function.Embedding.refl ι)
  intro α _ f
  induction hn : Nat.card α using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    cases isEmpty_or_nonempty α with
    | inl h => exact empty_generates _
    | inr h =>
      obtain ⟨i, hi⟩ := hb α f h
      refine generate_step _ i hi (hu (f i)) ?_
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← hn]
        exact Finite.card_subtype_lt (x := i) (by simp)
      exact ih _ hlt _ ((Function.Embedding.subtype (· ≠ i)).trans f) rfl

end HigherToposTheory.WielandTower.FiniteGEM
