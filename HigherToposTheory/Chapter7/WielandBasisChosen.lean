module

public import HigherToposTheory.Chapter7.WielandBasisInitial
public import HigherToposTheory.Chapter7.WielandBasisInjective
public import HigherToposTheory.Chapter7.WielandBasisWord

/-!
# Distinguished representatives of alternating shuffles
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.ShuffleBasis
open Exchange
noncomputable section

/-- The based word taking all `p` horizontal steps first. -/
def chosen {n : ℕ} (p : Fin (n + 1)) : Based n :=
  ⟨word (initial p), word_zero _, word_reduced _⟩

theorem chosen_injective (n : ℕ) : Function.Injective (chosen (n := n)) := by
  apply Function.Injective.of_comp (f := Subtype.val)
  exact (word_injective n).comp (initial_injective n)

end
end HigherToposTheory.WielandTower.ShuffleBasis
