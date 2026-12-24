module

import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.PresentableNCategories
import HigherToposTheory.Chapter6.ZeroToposTheorem

/-!
# Examples for HTT Remark 6.4.2.2

1. The category of sets is a presentable `1`-category which is not equivalent to a `0`-category.
   Otherwise it would be essentially small.
2. A presentable `n`-category with `n > 0` can be essentially small: the uncountable complete
   lattice of subsets of `ℕ` is a `0`-category, hence an `n`-category for every `n > 0`. This is
   why the source says "typically".
-/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.PresentableNCategories

/-- The nerve of the category of sets is not equivalent to a `0`-category. -/
theorem not_exists_isNCategory_zero_equivalence_nerve_type :
    ¬ ∃ (X : SSet.{u + 1}) (f : X ⟶ nerve (Type u)),
      IsNCategory 0 X ∧ SSet.categoricalEquivalences f := by
  rintro ⟨X, f, hX, hf⟩
  have := hX.quasicategory
  obtain ⟨K, hK, hq, g, hg⟩ :=
    isEssentiallySmallQuasicategory_of_isPresentableQuasicategory_zero hX
      ((isPresentableQuasicategory_iff_of_categoricalEquivalences hf).2
        isPresentableQuasicategory_nerve_type)
  exact not_isEssentiallySmallQuasicategory_nerve_type
    ⟨K, hK, hq, g ≫ f, SSet.categoricalEquivalences.comp_mem _ _ hg hf⟩

/-- The nerve of the partially ordered set of subsets of `ℕ`. -/
abbrev Subsets : SSet.{1} := nerve (ULift.{1} (Set ℕ))

/-- For `n ≥ 0`, the subsets of `ℕ` form a presentable `n`-category which is essentially small. -/
theorem subsets_essentiallySmall {n : ℤ} (hn : 0 ≤ n) :
    IsNCategory n Subsets ∧ IsIndAccessible.{0} Subsets ∧ AdmitsSmallColimits.{0, 1} Subsets ∧
      IsEssentiallySmallQuasicategory.{0} Subsets := by
  have h₀ : IsNCategory 0 Subsets := isNCategory_zero_nerve _
  have h := (isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (Set ℕ)).2
    fun s ↦ ⟨sSup s, isLUB_sSup s⟩
  exact ⟨h₀.of_le hn, h.1, h.2,
    forall_isNCategory_isEssentiallySmall_iff.2 le_rfl _ h₀ h.1 h.2⟩

/-- The subsets of `ℕ` and the category of sets are both presentable `1`-categories. Only the first
is essentially small. -/
example : ¬ ∃ f : Subsets ⟶ nerve (Type 0), SSet.categoricalEquivalences f :=
  fun ⟨f, hf⟩ ↦ not_exists_isNCategory_zero_equivalence_nerve_type
    ⟨_, f, isNCategory_zero_nerve _, hf⟩

end HigherToposTheoryExamples.PresentableNCategories
