module

public import HigherToposTheory.Chapter7.WielandBasisChosen
public import HigherToposTheory.Chapter7.WielandBasisSum

/-!
# Splitting off the distinguished shuffle word

All words in a shuffle have the same number of horizontal steps. Thus removing
the initial segment excludes every distinguished word from the remaining sum.
-/

@[expose] public section

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange CategoryTheory CategoryTheory.Limits SSet

noncomputable section

variable {n : ℕ}

/-- The complementary representatives occurring in the shuffle with `p` horizontal steps. -/
def otherTerms (p : Fin (n+1)) : Finset (Other n) :=
  (((Finset.univ : Finset (Fin n)).powersetCard p.val).erase (initial p)).attach.map
    { toFun := fun A =>
        ⟨⟨word A.val, word_zero _, word_reduced _⟩, by
          intro q h
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp A.property
          have heq := word_injective n h
          have hcard := (Finset.mem_powersetCard.mp hmem).2
          rw [heq, initial_card] at hcard
          exact hne (heq.trans (congrArg initial (Fin.ext hcard)))⟩
      inj' := by
        intro A B h
        apply Subtype.ext
        apply word_injective n
        exact congrArg (fun z : Other n => z.val.val) h }

/-- Each shuffle is its distinguished generator plus a sum over complementary words. -/
theorem image_eq_chosen_add (p : Fin (n+1)) :
    image n p.val = gen (chosen p).val + ∑ z ∈ otherTerms p, gen z.val.val := by
  rw [image_sum, otherTerms, Finset.sum_map]
  have h : initial p ∈ (Finset.univ : Finset (Fin n)).powersetCard p.val :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, initial_card p⟩
  rw [← Finset.add_sum_erase _ _ h]
  exact congrArg (gen (chosen p).val + ·) (Finset.sum_attach _ (fun A => gen (word A))).symm

end

end HigherToposTheory.WielandTower.ShuffleBasis
