module
public import HigherToposTheory.Chapter7.WielandFourCutBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

public section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis SimplicialSteenrod

/-- Every cut of a degenerate simplex has at least one degenerate face. -/
theorem allCuts_zero {A : Type} [AddCommMonoid A] {N : ℕ} {m : SimplexCategory}
    (k : ℕ) (β : ⦋N⦌ ⟶ m)
    (f : ∀ p q : ℕ, p+q = N+k → (⦋p⦌ ⟶ m) → (⦋q⦌ ⟶ m) → A)
    (g : ∀ p q h l r, (¬ Mono l ∨ ¬ Mono r) → f p q h l r = 0)
    (hb : ¬ Mono β) : allCuts k β f = 0 := by
  have hadj : ∃ t : Fin N, β.toOrderHom t.castSucc = β.toOrderHom t.succ := by
    by_contra! h
    apply hb
    rw [SimplexCategory.mono_iff_injective]
    apply StrictMono.injective
    exact Fin.strictMono_iff_lt_succ.mpr fun i =>
      lt_of_le_of_ne (β.toOrderHom.monotone Fin.castSucc_lt_succ.le) (h i)
  obtain ⟨t, ht⟩ := hadj
  unfold allCuts
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  split_ifs with hpq
  · unfold cut
    refine Finset.sum_eq_zero fun I _ => ?_
    split_ifs with h
    · apply g
      rcases adjacent_in_even_or_odd I t with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact Or.inl (not_mono_faceOfFinset_comp_of_adjacent _ h.2 ht h₀ h₁)
      · exact Or.inr (not_mono_faceOfFinset_comp_of_adjacent _ _ ht h₀ h₁)
    · rfl
  · rfl

end HigherToposTheory.WielandTower.FourOp.Specialize
